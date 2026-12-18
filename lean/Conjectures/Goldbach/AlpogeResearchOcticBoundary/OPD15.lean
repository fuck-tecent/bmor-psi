import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD14

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.DetFinThreeSuccAbove2 -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_397

theorem maxIdentity_152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : maxCoordinateValuation w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (scaledMinorValuationRatio D w δ' a k) (maxWronskianRatio D w a) = max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ maxCoordinateValuation w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * maxCoordinateValuation w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = maxCoordinateValuation w a := one_mul _
  have hb : w (scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    have e1 : scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k =
        4 * deletedCoordinateMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold scaledDifferentialMinor
      rw [← subEqMul_8 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 =
        maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
      unfold maxWronskianRatio
      rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (deletedCoordinateMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) :=
        mul_le_mul' h4 (univBound_16 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := maxIdentity_163 w _ _ _ hb
  have hN : maxCoordinateValuation w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold scaledMinorValuationRatio
  calc max (w (scaledDifferentialMinor D δ' a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a) =
        max (w (scaledDifferentialMinor D δ' a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 / maxCoordinateValuation w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (scaledDifferentialMinor D δ' a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) / maxCoordinateValuation w a ^ 3 :=
        (maxIdentity_197 _ _ _).symm
    _ = max (w (scaledDifferentialMinor D δ a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) / maxCoordinateValuation w a ^ 3 := by rw [hc]
    _ = max (w (scaledDifferentialMinor D δ a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 / maxCoordinateValuation w a ^ 3) :=
        maxIdentity_197 _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem maxIdentity_294 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (d : S.Dir) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a)) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) := by
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := fun g => mapEqZeroSize S d g
  have s1 := (detFinThree_5 D hw a).max (detFinThree_2 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.finsuppStrictBound.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k) (maxWronskianRatio D S.finsuppStrictBound a) =
      max (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k) (maxWronskianRatio D S.finsuppStrictBound a) := fun k =>
    maxIdentity_152 D S.finsuppStrictBound S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold maxScaledMinorRatio
  rw [max_comm, max_comm (maxWronskianRatio D S.finsuppStrictBound a)]
  exact maxIdentity_101 _ _ id Function.bijective_id _ key

theorem maxIdentity_184 (hR : ValuationSubmonoidCondition) (_hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s)))
    (nd : ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s))) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, false))) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) a) (S.finsuppStrictBound 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hDetFinThree_44 := S.ap d
  have heq := hs.eq
  have hNeInProof := hs.ne
  have hz0Impl : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (maxWronskianRatio D (S.w d) (equivPermLam k a)) (maxScaledMinorRatio D (S.w d) (S.δ d) (equivPermLam k a)) ^ 2
      = S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (finCasesDoneEq D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : subMemSubmodule a (algebraMap K F z) (i, false) = evalEqZero_3 (algebraMap K F z) i a := by
    simp [subMemSubmodule, resultantIffRoots]
  have key : max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) =
      max (univSup_4 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) := by
    unfold univSup_4
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine maxIdentity_101 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k (evalEqZero_3 (algebraMap K F z) 1 a))) _ =
        max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam (![0, 2, 1, 3] k) a)) _
      rw [finCasesEq_30, ← hG (![0, 2, 1, 3] k)]
      exact maxIdentity_85 hR D _ _ h2InProof_3 hDetFinThree_44 _ _ (powIdentity_694 a heq _)
        (valueNeZero_476 a hNeInProof _)
    · have hx : ∀ k, ¬ (S.w d (equivPermLam k a 0) ≠ maxCoordinateValuation (S.w d) (equivPermLam k a) ∧
          S.w d (equivPermLam k a 2) ≠ maxCoordinateValuation (S.w d) (equivPermLam k a)) := fun k => by
        rw [((finCasesDoneEq D (S.w d) (S.δ d) a).1 k).1]
        exact notLeSupMemUniv_2 (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := finCasesEq_22 _ hz0Impl a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have hPowEqInvPow_3 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have algebraMapIdentity_6 := fun k => powIdentity_694 a heq k
      have mulIdentity_16 := fun k => valueNeZero_476 a hNeInProof k
      refine maxIdentity_101 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 a)) _
        rw [mvPolynomialInProof, ← hG 0]
        exact maxIdentity_231 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 0) (mulIdentity_16 0) z hz (hx 0)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 a)) _
        rw [k1Impl, hzi, ← hG 3]
        exact maxIdentity_286 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 3) (mulIdentity_16 3) z⁻¹ z hPowEqInvPow_3 hz (hx 3)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 a)) _
        rw [k2Impl, ← hG 2]
        exact maxIdentity_231 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 2) (mulIdentity_16 2) z hz (hx 2)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 a)) _
        rw [k3, hzi, ← hG 1]
        exact maxIdentity_286 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 1) (mulIdentity_16 1) z⁻¹ z hPowEqInvPow_3 hz (hx 1)
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero
  have hc : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero memComplSingletonIff hB.1
  refine maxIdentity_254 key hc ?_
  have hM0Impl : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (valueNeZero_477 S.finsuppStrictBound a hs)) (le_max_left _ _))
  have hMdImpl : max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (valueNeZero_477 (S.w d) a hs)) (le_max_left _ _))
  have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dite_eq_right h0, dite_eq_right (fun h => m0 h.choose h.choose_spec)]
  have hMaxEqBy_48 : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push Not at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have hPowEqMul_11 : ∀ t : Γ, t ≠ 0 → logLeNatAbs (t ^ 2) = 2 * logLeNatAbs t := fun t ht => by
    rw [pow_two, mulBoundInProof_5 ht ht]; ring
  rw [twoNeZeroSizeEq S d, mulBoundInProof_5 memComplSingletonIff (pow_ne_zero 2 hMdImpl), mulBoundInProof_5 memComplSingletonIff hB.1, hPowEqMul_11 _ hMdImpl,
    maxIdentity_294 S a hs d, ← hPowEqMul_11 _ hM0Impl]
  linarith [negLeNegIffLogLeLogLe (pow_ne_zero 2 hM0Impl) hMaxEqBy_48]

theorem maxIdentity_141 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have eD := ((carrierInProof_16 (i, s)).2 hq).2.1
  have hb0Impl := valueNeZero_371 a hζ hs.ne (i, s) 0
  have hem := oneBound_258 S.finsuppStrictBound _ hb0Impl
  by_cases M0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  · have submoduleEqM : (i, s) = M0.choose := qEqC S a hζ hs d _ _ M0.choose_spec hq
    have hc : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 := submoduleEqM ▸ M0.choose_spec
    have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a)
          (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold xi2; rw [dite_eq_right h0, dite_eq_left M0, ← submoduleEqM]
    have nR : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold ToMultisetCondition at nR
    rw [ite_eq_left hc, unfoldOneIdentityEq D S.finsuppStrictBound a hζ hD] at nR
    have hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) <
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4
            = ((firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4
            = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 2 *
              (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := notAlgebraMap_4 hC hT S a z X hz hs d (i, s) hq hlowImpl
    have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) := by
      unfold padicIntIffValuation; rw [dite_eq_right h0, dite_eq_left M0, ← submoduleEqM]
    rw [eD, nonnegativeIdentity_6, ite_eq_right nd, e0]
    exact maxIdentity_188 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
      unfold xi2; rw [dite_eq_right h0, dite_eq_right M0]
    have hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := notAlgebraMap_4 hC hT S a z X hz hs d (i, s) hq hlowImpl
    have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
      unfold padicIntIffValuation; rw [dite_eq_right h0, dite_eq_right M0]
    have B := maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [aIdentity_140] at B
    rw [eD, nonnegativeIdentity_6, ite_eq_right nd, e0, univSupIdentity_11 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [aIdentity_140]
    · exact maxIdentity_184 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem univEqMax_9 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem maxLeftCommEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c := by
  simp only [maxCoordinateValuation, univEqMax_9]
  simp
  rw [max_left_comm (w (c 2))]

theorem finCasesAcRflEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_9] <;> ac_rfl

theorem equivPermIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  simp only [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivativeIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = maxCoordinateValuation w c ↔ w (c 2) ≠ maxCoordinateValuation w c) :
    derivativeInProof_2 D w δ ![c 0, c 2, c 1, c 3] = derivativeInProof_2 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold derivativeInProof_2
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have x2Impl : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, maxLeftCommEq, equivPermIdentity_28, x0, x2Impl]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = maxCoordinateValuation w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = maxCoordinateValuation w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem univSupIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = maxCoordinateValuation w a ↔ w (a 2) ≠ maxCoordinateValuation w a)
    (hAddNeZero_2 : w (a 0) = maxCoordinateValuation w a ↔ w (a 3) ≠ maxCoordinateValuation w a) :
    univSup_4 D w δ ![a 0, a 2, a 1, a 3] = univSup_4 D w δ a := by
  have equivPerm : ∀ k k' : Fin 4, equivPermLam k ![a 0, a 2, a 1, a 3] = equivPermLam k' a →
      derivativeInProof_2 D w δ (equivPermLam k ![a 0, a 2, a 1, a 3]) = derivativeInProof_2 D w δ (equivPermLam k' a) := by
    intro k k' e; rw [e]
  have e0 : equivPermLam 0 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 0 a) 0, (equivPermLam 0 a) 2, (equivPermLam 0 a) 1,
      (equivPermLam 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : equivPermLam 1 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 2 a) 0, (equivPermLam 2 a) 2, (equivPermLam 2 a) 1,
      (equivPermLam 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : equivPermLam 2 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 1 a) 0, (equivPermLam 1 a) 2, (equivPermLam 1 a) 1,
      (equivPermLam 1 a) 3] := by funext i; fin_cases i <;> rfl
  have e3Impl : equivPermLam 3 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 3 a) 0, (equivPermLam 3 a) 2, (equivPermLam 3 a) 1,
      (equivPermLam 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (equivPermLam k a 1) = maxCoordinateValuation w (equivPermLam k a) ↔ w (equivPermLam k a 2) ≠ maxCoordinateValuation w (equivPermLam k a)) := by
    intro k
    rw [finCasesAcRflEq]
    fin_cases k <;> simp only [equivPermLam, existsFrameFlat] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact hAddNeZero_2
    · constructor
      · intro e e'; exact (hAddNeZero_2.mp e') e
      · intro e; by_contra e'; exact e (hAddNeZero_2.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold univSup_4
  rw [univEqMax_9, univEqMax_9, e0, e1, e2, e3Impl, derivativeIdentity_51 D w δ _ (g 0),
    derivativeIdentity_51 D w δ _ (g 2), derivativeIdentity_51 D w δ _ (g 1),
    derivativeIdentity_51 D w δ _ (g 3)]
  rw [max_left_comm (derivativeInProof_2 D w δ (equivPermLam 2 a))]

theorem jDistinct_3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordinateValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordinateValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordinateValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordinateValuation w a ^ 8 → w y < maxCoordinateValuation w a ^ 8 → w t < maxCoordinateValuation w a ^ 8 →
      w (x + y - t) < maxCoordinateValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hKEqFinCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hKEqFinCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem existsMemEqSupUnivEq_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (existsDenCast : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordinateValuation w a) :
    w (a k) = maxCoordinateValuation w a ∧ w (a l) = maxCoordinateValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordinateValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := jDistinct_3 w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordinateValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem ltOfLtOfLeZeroLtIffLt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have h0 : 0 < maxCoordinateValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairValuationRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem univSupIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : SubMatrixRelEqCases D a) (s : Bool)
    (hq : firstPairValuationRatio w (subMemSubmodule a ζ (1, s)) < 1) :
    univSup_4 D w δ (subMemSubmodule a ζ (1, false)) = univSup_4 D w δ a := by
  have hc : subMemSubmodule a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := ltOfLtOfLeZeroLtIffLt w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [maxLeftCommEq] at p0 p2
    have hValueNeZero_39 : w (a 0) < maxCoordinateValuation w a := p0
    have p2' : w (a 2) < maxCoordinateValuation w a := p2
    obtain ⟨b1Impl, b3Impl⟩ := existsMemEqSupUnivEq_5 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact hValueNeZero_39
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact univSupIdentity_14 D w δ a ⟨fun _ => p2'.ne, fun _ => b1Impl⟩
      ⟨fun e => absurd e hValueNeZero_39.ne, fun e => absurd b3Impl e⟩
  · have hc' : subMemSubmodule a ζ (1, true) = existsFrameFlat ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : maxCoordinateValuation w (existsFrameFlat ![a 0, a 2, a 1, a 3]) = maxCoordinateValuation w a := by
      rw [show existsFrameFlat ![a 0, a 2, a 1, a 3] = equivPermLam 2 ![a 0, a 2, a 1, a 3] from rfl,
        finCasesAcRflEq, maxLeftCommEq]
    obtain ⟨p1, p3Impl⟩ := ltOfLtOfLeZeroLtIffLt w (existsFrameFlat ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 p3Impl
    have p1' : w (a 1) < maxCoordinateValuation w a := p1
    have hMvPolynomialIdentity_43 : w (a 3) < maxCoordinateValuation w a := p3Impl
    obtain ⟨b0Impl, b2Impl⟩ := existsMemEqSupUnivEq_5 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact hMvPolynomialIdentity_43)
    exact univSupIdentity_14 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd b2Impl e⟩
      ⟨fun _ => hMvPolynomialIdentity_43.ne, fun _ => b0Impl⟩

theorem maxIdentity_181 (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, logLeNatAbs (max (u k) c) = logLeNatAbs (max (v k) c)) :
    logLeNatAbs (max (Finset.univ.sup u) c) = logLeNatAbs (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (maxIff.mp e).2
  have f : ∀ x y : Γ, logLeNatAbs (max (max x y) c) = max (logLeNatAbs (max x c)) (logLeNatAbs (max y c)) := fun x y => by
    rw [← maxIdentity_21 (ne x) (ne y), max_max_max_comm, max_self]
  rw [univEqMax_9, univEqMax_9, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem oneBound_292 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem powLeOne_16 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact oneBound_292 w c

theorem oneIdentity_393 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem subLtOne_36 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := oneIdentity_393 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := powLeOne_16 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have h8Impl : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h8Impl

theorem powBoundInProof_1441 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := oneIdentity_393 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (subLtOne_36 w h2 hζ)
  have h8Impl : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [h8Impl] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have hr2Impl : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le hr2Impl ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have haddImpl := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp haddImpl
  rw [add_neg_cancel, h0, w.map_neg, max_self] at haddImpl
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact haddImpl) hp
  have hRootNeValuation : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have he2Impl : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self hRootNeValuation, mul_one]
  have ofMulPow_2 : (2 : F) ≠ 0 := fun e => hRootNeValuation (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ ofMulPow_2
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE he2Impl

theorem powEqMul_45 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, ofLexIdentity_13]
    simp
  | succ n ih =>
    rw [pow_succ, mulBoundInProof_5 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem maxDistinct_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (_hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * logLeNatAbs (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a)) ≤ logLeNatAbs X := by
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := mapEqZeroSize S d
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    have h' : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    unfold maxWronskianRatio
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide)) (le_antisymm h zero_le)
  have h8Impl : S.finsuppStrictBound 8 ≤ 1 := by
    have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    intro k
    have hH := subLePow_10 S d a k
    have h1 : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) a k) ≤
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      have e : scaledDifferentialMinor D (S.δ d) a k = (scaledDifferentialMinor D (S.δ d) a k - scaledDifferentialMinor D S.δ0 a k) + scaledDifferentialMinor D S.δ0 a k := by ring
      rw [e]
      refine (S.finsuppStrictBound.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound a ≤ 1 * maxWronskianRatio D S.finsuppStrictBound a := mul_le_mul_left h8Impl _
          _ = maxWronskianRatio D S.finsuppStrictBound a := one_mul _
          _ ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := le_max_left _ _
      · have h3 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
          rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [scaledMinorValuationRatio, div_eq_mul_inv]
    calc S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) a k) * (maxCoordinateValuation S.finsuppStrictBound a ^ 3)⁻¹ ≤
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) * maxCoordinateValuation S.finsuppStrictBound a ^ 3 * (maxCoordinateValuation S.finsuppStrictBound a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have mvPolynomialInProof_1025 : AtTopCondition (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a))
      (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a)) :=
    (detFinThree_5 D hw a).max (detFinThree_2 D hw (S.δ d) a)
  have hM' : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a) ≠ 0 := fun e => hep (maxIff.mp e).1
  have hle : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt mvPolynomialInProof_1025.1.mp hM', ?_⟩
  rw [mvPolynomialInProof_1025.2]
  have l1 := negLeNegIffLogLeLogLe hM' hle
  have hM0Impl : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 := fun e => hep (maxIff.mp e).1
  have hx : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    rw [xi2, dite_eq_right h0, dite_eq_right (fun ⟨q, hq⟩ => m0 q hq)]
  have l2Impl := negLeNegIffLogLeLogLe (pow_ne_zero 4 hM0Impl) (hx ▸ hB.2.2.1)
  rw [powEqMul_45 hM0Impl, powEqMul_45 hB.1] at l2Impl
  push_cast at l2Impl
  linarith

theorem univIdentity_65 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem addIdentity_1049 {F : Type} (c : Fin 4 → F) : existsFrameFlat c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem addIdentity_1037 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : scaledDifferentialMinor D δ (existsFrameFlat c) k = scaledDifferentialMinor D δ c (k + 2) := by
  unfold scaledDifferentialMinor
  congr 1
  fin_cases k <;> simp only [deletedCoordinateMinor, Matrix.det_fin_three] <;>
    simp [existsFrameFlat, Fin.succAbove] <;> ring

theorem addIdentity_1213 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (existsFrameFlat c) = equivPermLam (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem univSupIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ (existsFrameFlat c) = maxScaledMinorRatio D w δ c ∧
      univSup_4 D w δ (existsFrameFlat c) = univSup_4 D w δ c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := finCasesAcRflEq w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hA, addIdentity_1049]
    exact congrArg (· / maxCoordinateValuation w c ^ 2) (univIdentity_65
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)))
  · have hm : scaledMinorValuationRatio D w δ (existsFrameFlat c) = fun k => scaledMinorValuationRatio D w δ c (k + 2) := by
      funext k; simp only [scaledMinorValuationRatio, hA, addIdentity_1037]
    unfold maxScaledMinorRatio
    rw [hm]
    exact univIdentity_65 (Equiv.addRight (2 : Fin 4)) (scaledMinorValuationRatio D w δ c)
  · unfold univSup_4
    simp only [addIdentity_1213]
    exact univIdentity_65 (Equiv.addRight (2 : Fin 4)) (fun k => derivativeInProof_2 D w δ (equivPermLam k c))

theorem powIdentity_1010 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (aevalMvPolynomial_21 : D ζ = 0) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 + ζ ^ 2 * (scaledDifferentialMinor D δ a 0 + ζ ^ 4 * (a 3 * coordinateWronskian D a 1 2 + a 1 * coordinateWronskian D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 2 3 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 + ζ * (scaledDifferentialMinor D δ a 3 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 0 2 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 0 1 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 0 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, evalEqZero_3]
  simp [Fin.succAbove, aevalMvPolynomial_21]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem powBoundInProof_1273 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (hNeInProof : ∀ i, a i ≠ 0) :
    w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 + ζ ^ 2 * (scaledDifferentialMinor D δ a 0 + ζ ^ 4 * (a 3 * coordinateWronskian D a 1 2 + a 1 * coordinateWronskian D a 2 3)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 + ζ * (scaledDifferentialMinor D δ a 3 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 2)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
  have hnA : maxCoordinateValuation w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun i j => by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * maxCoordinateValuation w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * maxCoordinateValuation w a := fun i => by
    rw [map_mul]; exact mul_le_mul' detFinThree_18 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * maxCoordinateValuation w a →
      w (c * x * coordinateWronskian D a i j) ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (hplImpl i j)).trans (le_of_eq ?_)
    rw [one_mul, show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have injInd : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have w1Impl : w (1 : F) ≤ 1 := by rw [map_one]
  have hValuationIdentity_102 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, e3Impl⟩ := powIdentity_1010 D δ ζ aevalMvPolynomial_21 a
  rw [e0, e1, e2, e3Impl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ injInd (hη 3))
      (term _ _ _ _ injInd (hη 1))) (term _ _ _ _ injInd (hE 3))) (term _ _ _ _ injInd (hE 1))
  · exact w.map_add_le (term _ _ _ _ w1Impl (hη 1)) (term _ _ _ _ w1Impl (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ injInd (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ injInd (hE 3))
  · exact w.map_add_le (term _ _ _ _ hValuationIdentity_102 (hη 3)) (term _ _ _ _ hValuationIdentity_102 (hE 3))

theorem oneIdentity_433 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem maxIdentity_139 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem mulIdentity_1558 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, evalEqZero_3]
  ring

theorem matrixDetFinThreeEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDifferentialMinor D δ ![a 2, a 3, a 0, a 1] 0 = scaledDifferentialMinor D δ a 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem maxIdentity_190 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 2 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hz := oneIdentity_433 w ζ hζ
  have hz4Impl : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : evalEqZero_3 ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    rw [hb]; simp only [maxCoordinateValuation, univEqMax_9]; simp [hz]; ac_rfl
  obtain ⟨analyticAtInProof, expLeNorm⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at analyticAtInProof expLeNorm
  have hValueNeZero_32 : w (a 0) < maxCoordinateValuation w a := analyticAtInProof
  have hAbsLeIdentity_2 : w (a 3) < maxCoordinateValuation w a := by
    have e : w ((evalEqZero_3 ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at expLeNorm
  obtain ⟨e1, e2⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hValueNeZero_32
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hAbsLeIdentity_2)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : equivPermLam 2 (evalEqZero_3 ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : equivPermLam 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : maxCoordinateValuation w (equivPermLam 2 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a := by rw [finCasesAcRflEq, hnb]
  have hAlgebraMapIdentity_26 : maxCoordinateValuation w (equivPermLam 2 a) = maxCoordinateValuation w a := finCasesAcRflEq w a 2
  have hu1 : derivativeInProof_2 D w δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a))) := by
    unfold derivativeInProof_2; rw [hnc, ite_eq_left]; rw [hc]; exact e2
  have hPlaceIdentity_3 : derivativeInProof_2 D w δ (equivPermLam 2 a) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 a)) := by
    unfold derivativeInProof_2; rw [hAlgebraMapIdentity_26, ite_eq_left]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun i j => by
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 := fun k => by
    have h1 : scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ a := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
    calc w (scaledDifferentialMinor D δ a k) = scaledMinorValuationRatio D w δ a k * maxCoordinateValuation w a ^ 3 := by
          rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * maxCoordinateValuation w a ^ 3 := ⟨_, rfl⟩
  have monicInProof_33 : w (scaledDifferentialMinor D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have inlInProof_58 : ∀ i j l, w (a i * coordinateWronskian D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (coordinateWronskian D a j l) ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := mul_le_mul' (ha i) (hplImpl j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
          rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a * maxCoordinateValuation w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, frameInProof_9, -⟩ := powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = scaledDifferentialMinor D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at frameInProof_9
  rw [← hm] at monicInProof_33
  have logSc : w e ≤ w 2 * G := frameInProof_9.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have hMulLeOfLeOneLeftIdentity_3 : w e ≤ G := logSc.trans (mul_le_of_le_one_left' h2.le)
  have hGLeLam : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (inlInProof_58 1 0 3) (inlInProof_58 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w monicInProof_33 (by rw [map_mul, hz4Impl, one_mul]; exact hGLeLam)
  have hNatDegreeLeAdd_2 : a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1 = a 0 * coordinateWronskian D a 1 3 := by simp only [coordinateWronskian]; ring
  have hp1 : coordinateWronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * coordinateWronskian D a 1 3 := by
    simp [coordinateWronskian, aevalMvPolynomial_21]; ring
  have hp2 : coordinateWronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, aevalMvPolynomial_21]; ring
  have hp3 : coordinateWronskian D ![a 2, a 3, a 0, a 1] 1 3 = -coordinateWronskian D a 1 3 := by simp [coordinateWronskian]
  have hPowEqZeroLe : coordinateWronskian D ![a 2, a 3, a 0, a 1] 2 3 = coordinateWronskian D a 0 1 := by simp [coordinateWronskian]
  have hb2 : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * coordinateWronskian D a 1 3) * (ζ * coordinateWronskian D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold equivPerm_6; rw [mulIdentity_1558, hb2, hp1, hp2]; rfl
  have hA2 : equivPerm_6 D δ (equivPermLam 2 a) =
      (m ^ 2 + a 3 * a 0 * (-coordinateWronskian D a 1 3) * coordinateWronskian D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold equivPerm_6; rw [matrixDetFinThreeEq_4, ← hm, hp3, hPowEqZeroLe]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * coordinateWronskian D a 1 3) +
      ζ ^ 4 * ((a 0 * coordinateWronskian D a 1 3) * (a 3 * coordinateWronskian D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1) +
      ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) * hNatDegreeLeAdd_2
  have hGT : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' monicInProof_33 (inlInProof_58 0 1 3)
      · rw [map_mul, hz4Impl, one_mul, map_mul]; exact mul_le_mul' (inlInProof_58 0 1 3) (inlInProof_58 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX hMulLeOfLeOneLeftIdentity_3
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' logSc hMulLeOfLeOneLeftIdentity_3
  have hkeyImpl : maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < maxCoordinateValuation w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 inlInr)
    rw [← mul_le_mul_iff_left₀ pos]
    calc maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) * maxCoordinateValuation w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a ^ 6 * maxCoordinateValuation w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := hGT
      _ = w 2 * M ^ 2 * maxCoordinateValuation w a ^ 6 := by
          rw [hG, pow_two, show maxCoordinateValuation w a ^ 6 = maxCoordinateValuation w a ^ 3 * maxCoordinateValuation w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, hPlaceIdentity_3, ← hM, maxIdentity_139 w _ _ _ _ _ hz4Impl hkeyImpl]

theorem oneIdentity_403 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem maxIdentity_200 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem matrixDetFinThreeEq_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 3 b) 0 = -scaledDifferentialMinor D δ b 3 ∧ scaledDifferentialMinor D δ (equivPermLam 1 b) 0 = -scaledDifferentialMinor D δ b 1 := by
  constructor <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, Fin.succAbove] <;> ring

theorem equivPermEqPow_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ^ 2 -
        2 * (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) *
          (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) +
        2 * ζ ^ 2 * scaledDifferentialMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDifferentialMinor D δ a 1 * (a 3 * coordinateWronskian D a 0 2) := by
  obtain ⟨h3, -⟩ := matrixDetFinThreeEq_13 D δ (evalEqZero_3 ζ 2 a)
  obtain ⟨-, h1⟩ := matrixDetFinThreeEq_13 D δ a
  have e1 : equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 0 3) := by
    rw [equivPerm_6, h3]
    have c0 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 1 = a 2 := rfl
    have c2 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 2 = ζ * a 3 := rfl
    have c3Impl : equivPermLam 3 (evalEqZero_3 ζ 2 a) 3 = a 0 := rfl
    simp only [coordinateWronskian, c0, c1, c2, c3Impl, Derivation.leibniz, aevalMvPolynomial_21, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : equivPerm_6 D δ (equivPermLam 1 a) * a 1 ^ 7 =
      scaledDifferentialMinor D δ a 1 ^ 2 - a 0 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 2 3 := by
    rw [equivPerm_6, h1]
    have c0 : equivPermLam 1 a 0 = a 1 := rfl
    have c1 : equivPermLam 1 a 1 = a 0 := rfl
    have c2 : equivPermLam 1 a 2 = a 3 := rfl
    have c3Impl : equivPermLam 1 a 3 = a 2 := rfl
    simp only [coordinateWronskian, c0, c1, c2, c3Impl]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [coordinateWronskian] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - scaledDifferentialMinor D δ a 1 ^ 2)) * hζ

theorem maxIdentity_282 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 3 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 1 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hNeInProof := hs.ne
  have oneIdentity_122 := oneIdentity_403 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at oneIdentity_122; exact zero_ne_one oneIdentity_122
  have hpos : 0 < maxCoordinateValuation w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : maxCoordinateValuation w a ≠ 0 := hpos.ne'
  have hDetFinThree_7 : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simp only [maxCoordinateValuation, univEqMax_9]
    simp [evalEqZero_3, oneIdentity_122]
    ac_rfl
  obtain ⟨p0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hNeInProof 0) hq
  rw [hDetFinThree_7] at p0 p1
  have hValueNeZero_39 : w (a 0) < maxCoordinateValuation w a := p0
  have hMvPolynomialIdentity_43 : w (a 3) < maxCoordinateValuation w a := by
    have e : evalEqZero_3 ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, oneIdentity_122, one_mul] at p1
  obtain ⟨b1Impl, -⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact hValueNeZero_39
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hMvPolynomialIdentity_43)
  have c0 : w (equivPermLam 3 (evalEqZero_3 ζ 2 a) 0) = maxCoordinateValuation w a := by
    show w (ζ * a 1) = maxCoordinateValuation w a
    rw [map_mul, oneIdentity_122, one_mul, b1Impl]
  have n1 : derivativeInProof_2 D w δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a))) := by
    rw [derivativeInProof_2, finCasesAcRflEq, hDetFinThree_7, ite_eq_left c0]
  have n2Impl : derivativeInProof_2 D w δ (equivPermLam 1 a) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 1 a)) := by
    rw [derivativeInProof_2, finCasesAcRflEq, ite_eq_left (show w (equivPermLam 1 a 0) = maxCoordinateValuation w a from b1Impl)]
  rw [n1, n2Impl]
  congr 1
  set M := max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) with hM
  have hm : w (scaledDifferentialMinor D δ a 1) ≤ M * maxCoordinateValuation w a ^ 3 := by
    calc w (scaledDifferentialMinor D δ a 1) = scaledMinorValuationRatio D w δ a 1 * maxCoordinateValuation w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * maxCoordinateValuation w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := scaledMinorValuationRatio D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * coordinateWronskian D a 0 2) ≤ M * maxCoordinateValuation w a ^ 3 := by
    have hplImpl : w (coordinateWronskian D a 0 2) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * coordinateWronskian D a 0 2) = w (a 3) * w (coordinateWronskian D a 0 2) := map_mul _ _ _
      _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) hplImpl
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
          rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * maxCoordinateValuation w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * maxCoordinateValuation w a ^ 3 with hQ
  have hE : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤
      w 2 * Q :=
    (powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hNeInProof).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hGt_9 : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, oneIdentity_122, one_mul]; exact hm)
      (by rw [map_mul, map_pow, oneIdentity_122, one_pow, one_mul]; exact hp)
  have hR : w ((scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ^ 2 -
        2 * (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) *
          (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) +
        2 * ζ ^ 2 * scaledDifferentialMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDifferentialMinor D δ a 1 * (a 3 * coordinateWronskian D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE hGt_9
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hGt_9) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, oneIdentity_122, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, oneIdentity_122, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * maxCoordinateValuation w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (equivPermEqPow_9 D δ ζ hζ aevalMvPolynomial_21 a (hNeInProof 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, oneIdentity_122, one_pow, one_mul, b1Impl] at e
    rw [e]
    exact hR
  have key : maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := maxCoordinateValuation w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * maxCoordinateValuation w a ^ 7 := by
          rw [show maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a * maxCoordinateValuation w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * maxCoordinateValuation w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [maxIdentity_200 w _ _ _ _ key, map_mul, map_pow, oneIdentity_122, one_pow, one_mul]

theorem powIdentity_772 {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 z hMulIdentity_33 detFinThree_40 hMulEqBy_41 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (hp : x0 * hMulIdentity_33 - x1 * detFinThree_40 + powBoundInProof_2 * hMulEqBy_41 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * detFinThree_40 - powBoundInProof_2 * hMulEqBy_41))) ^ 2 +
        -(z ^ 2 * hMulIdentity_33) * (x2Impl ^ 8 * (z * x1) * (z * detFinThree_40) +
          (x0 ^ 8 - (z * powBoundInProof_2) ^ 8) * x0 * -(z ^ 2 * hMulIdentity_33)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + hMulIdentity_33 * (x2Impl ^ 8 * powBoundInProof_2 * hMulEqBy_41 + (x0 ^ 8 - x1 ^ 8) * x0 * hMulIdentity_33)) =
    2 * (x0 ^ 8 * m * hMulIdentity_33 - z ^ 4 * x1 * x2Impl ^ 8 * hMulIdentity_33 * detFinThree_40 + z ^ 4 * x0 * powBoundInProof_2 ^ 8 * hMulIdentity_33 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * hMulIdentity_33)) := by
  linear_combination
    (x0 * (hMulEqBy_41 ^ 2 * x0 ^ 6 * powBoundInProof_2 ^ 2 * z ^ 4 - 2 * hMulEqBy_41 * detFinThree_40 * x0 ^ 6 * x1 * powBoundInProof_2 * z ^ 4 +
      2 * hMulEqBy_41 * m * x0 ^ 6 * powBoundInProof_2 + detFinThree_40 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * detFinThree_40 * m * x0 ^ 6 * x1 -
      hMulIdentity_33 ^ 2 * powBoundInProof_2 ^ 8 * z ^ 4)) * hz +
    (-(hMulIdentity_33 ^ 2 * x0 * z ^ 4)) * heq +
    (-(hMulEqBy_41 * x0 ^ 7 * powBoundInProof_2 * z ^ 4) + detFinThree_40 * x0 ^ 7 * x1 * z ^ 4 + hMulIdentity_33 * x0 ^ 8 * z ^ 4 -
      hMulIdentity_33 * x2Impl ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem maxIdentity_126 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem oneIdentity_435 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem maxIdentity_240 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 0 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hwz := oneIdentity_435 w ζ hζ
  have heq := hs.eq
  set N := maxCoordinateValuation w a with hXIdentity_2
  set M := max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) with hMdefImpl
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : maxWronskianRatio D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
    have e : scaledMinorValuationRatio D w δ a k * N ^ 3 = w (scaledDifferentialMinor D δ a k) := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = N := by
    simp only [hXIdentity_2, maxCoordinateValuation, univEqMax_9]
    simp [evalEqZero_3, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have hValueNeZero_39 : w (a 0) < N := p0
  have hMvPolynomialIdentity_43 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, b2Impl⟩ := existsMemEqSupUnivEq_5 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hValueNeZero_39
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hMvPolynomialIdentity_43)
  have singleIdentity : derivativeInProof_2 D w δ (equivPermLam 0 a) = N * w (equivPerm_8 D δ a) := by
    rw [show equivPermLam 0 a = a from rfl]
    unfold derivativeInProof_2
    rw [ite_eq_right hValueNeZero_39.ne, ite_eq_left b2Impl]
  have evalIdentity : derivativeInProof_2 D w δ (equivPermLam 0 (evalEqZero_3 ζ 2 a)) = N * w (equivPerm_8 D δ (evalEqZero_3 ζ 2 a)) := by
    rw [show equivPermLam 0 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 a from rfl]
    unfold derivativeInProof_2
    rw [hnb, show (evalEqZero_3 ζ 2 a) 0 = a 0 from rfl, show (evalEqZero_3 ζ 2 a) 2 = a 2 from rfl,
      ite_eq_right hValueNeZero_39.ne, ite_eq_left b2Impl]
  have hNonnegativeEqKey : coordinateWronskian D (evalEqZero_3 ζ 2 a) 1 3 = -(ζ ^ 2 * coordinateWronskian D a 1 3) := by
    simp [coordinateWronskian, evalEqZero_3, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  have invPosCastPosLt : coordinateWronskian D (evalEqZero_3 ζ 2 a) 0 1 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, evalEqZero_3, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  have hp : a 0 * coordinateWronskian D a 1 3 - a 1 * coordinateWronskian D a 0 3 + a 3 * coordinateWronskian D a 0 1 = 0 := by
    simp only [coordinateWronskian]
    ring
  obtain ⟨-, -, hE, -⟩ := powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne
  set e := scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 *
    (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) with he
  have hmb : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = e - ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 *
      (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) := by
    rw [he]
    ring
  have hdiff : equivPerm_8 D δ (evalEqZero_3 ζ 2 a) - ζ ^ 4 * equivPerm_8 D δ a =
      (2 * (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))) / a 2 ^ 14 := by
    rw [← powIdentity_772 (a 0) (a 1) (a 2) (a 3) ζ (coordinateWronskian D a 1 3) (coordinateWronskian D a 0 3) (coordinateWronskian D a 0 1)
      (scaledDifferentialMinor D δ a 2) e hζ heq hp]
    unfold equivPerm_8 eighthPowerDifference
    rw [hNonnegativeEqKey, invPosCastPosLt, hmb]
    simp only [evalEqZero_3, Matrix.cons_val]
    ring
  have hPowIdentity_711 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← hPowIdentity_711]
    exact mul_le_mul' (hai 0) (hplImpl 1 3)
  have hEImpl : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have hE1 : w e ≤ M * N ^ 3 := hEImpl.trans (mul_le_of_le_one_left' hw2Impl)
  have hZImpl : w (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ hE1 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' hw2Impl).trans hY
  have hS : w (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (scaledDifferentialMinor D δ a 2) * w (coordinateWronskian D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (hplImpl 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (coordinateWronskian D a 1 3) * w (coordinateWronskian D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (hplImpl 1 3)) (hplImpl 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (coordinateWronskian D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (hplImpl 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) hEImpl) hZImpl
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (equivPerm_8 D δ (evalEqZero_3 ζ 2 a) - ζ ^ 4 * equivPerm_8 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, b2Impl, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ inlInr,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 13)]
    exact hR
  rw [singleIdentity, evalIdentity, maxIdentity_126 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem oneIdentity_354 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem matrixDetFinThreeEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [equivPermLam, Fin.succAbove]
  ring

theorem matrixDetFinThreeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 3 c) 2 = -scaledDifferentialMinor D δ c 1 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [equivPermLam, Fin.succAbove]
  ring

theorem powIdentity_1196 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem powBoundInProof_1449 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have hZModEqLinearCombination : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have hOneIdentity_12 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY hZModEqLinearCombination
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY hOneIdentity_12)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have i1Impl : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have i2Impl : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have i3Impl : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le i1Impl i2Impl) i3Impl)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem powBoundInProof_1579 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := oneIdentity_354 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, powIdentity_1196 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact powBoundInProof_1449 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem maxIdentity_177 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem maxIdentity_242 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 1 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 3 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have wz := oneIdentity_354 w hζ
  have hz0Impl : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simp only [maxCoordinateValuation, univEqMax_9]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have q3Impl : w (a 3) < maxCoordinateValuation w a := by
    have e : w (evalEqZero_3 ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have hRightNeZeroOfMulDistinct : w (a 0) < maxCoordinateValuation w a := q0
  obtain ⟨t1, -⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact hRightNeZeroOfMulDistinct
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact q3Impl)
  have n1 : derivativeInProof_2 D w δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a))) := by
    have c0 : w (equivPermLam 1 (evalEqZero_3 ζ 2 a) 0) ≠ maxCoordinateValuation w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact q3Impl.ne
    have c2 : w (equivPermLam 1 (evalEqZero_3 ζ 2 a) 2) = maxCoordinateValuation w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold derivativeInProof_2
    rw [finCasesAcRflEq, hb, ite_eq_right c0, ite_eq_left c2]
  have toNNRealSubmodule : derivativeInProof_2 D w δ (equivPermLam 3 a) = maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 3 a)) := by
    unfold derivativeInProof_2
    rw [finCasesAcRflEq, ite_eq_right (show w (equivPermLam 3 a 0) ≠ maxCoordinateValuation w a from q3Impl.ne),
      ite_eq_left (show w (equivPermLam 3 a 2) = maxCoordinateValuation w a from t1)]
  have hN : maxCoordinateValuation w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 2 := by
    intro i j
    have e : w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDifferentialMinor D δ a 1) ≤ max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 3 := by
    have e1 : scaledMinorValuationRatio D w δ a 1 ≤ maxScaledMinorRatio D w δ a := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ 1)
    have e2 : w (scaledDifferentialMinor D δ a 1) = scaledMinorValuationRatio D w δ a 1 * maxCoordinateValuation w a ^ 3 := by
      unfold scaledMinorValuationRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne).2.2.2
  have hY' : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤
      w 2 * (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have frameInProof_9 : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  have e1 : equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) = ((ζ * a 3) ^ 7 * (-scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold equivPerm_8 eighthPowerDifference coordinateWronskian
    rw [matrixDetFinThreeEq_5]
    rfl
  have e3Impl : equivPerm_8 D δ (equivPermLam 3 a) = (a 3 ^ 7 * (-scaledDifferentialMinor D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold equivPerm_8 eighthPowerDifference coordinateWronskian
    rw [matrixDetFinThreeEq_2]
    rfl
  have ha1Impl := hs.ne 1
  have hB := powBoundInProof_1579 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3) (scaledDifferentialMinor D δ a 1)
    ((equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a)) (maxCoordinateValuation w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (hplImpl 0 2) (hplImpl 2 3) hmi hY' (by
      rw [e1, e3Impl, frameInProof_9]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) ≤
      w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 := by
    have hpos : 0 < maxCoordinateValuation w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * maxCoordinateValuation w a ^ 13
        = w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * maxCoordinateValuation w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 * maxCoordinateValuation w a ^ 13) := hB
      _ = w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 * maxCoordinateValuation w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, toNNRealSubmodule, maxIdentity_177 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem maxIdentity_198 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : logLeNatAbs c ≤ logLeNatAbs c')
    (h : logLeNatAbs (max u c) = logLeNatAbs (max v c)) : logLeNatAbs (max u c') = logLeNatAbs (max v c') := by
  have key : ∀ x : Γ, logLeNatAbs (max x c') = max (logLeNatAbs (max x c)) (logLeNatAbs c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [maxIdentity_21 hx hc', maxIdentity_21 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem maxIdentity_70 {x0 x1 x2Impl powBoundInProof_2 y0Impl y1Impl y2 hRLeY c : Γ} (hc : c ≠ 0)
    (h0 : logLeNatAbs (max x0 c) = logLeNatAbs (max y0Impl c)) (h1 : logLeNatAbs (max x1 c) = logLeNatAbs (max y1Impl c))
    (h2 : logLeNatAbs (max x2Impl c) = logLeNatAbs (max y2 c)) (h3 : logLeNatAbs (max powBoundInProof_2 c) = logLeNatAbs (max hRLeY c)) :
    logLeNatAbs (max (max x0 (max x1 (max x2Impl powBoundInProof_2))) c) = logLeNatAbs (max (max y0Impl (max y1Impl (max y2 hRLeY))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (maxIff.mp e).2
  have f : ∀ x y : Γ, logLeNatAbs (max (max x y) c) = max (logLeNatAbs (max x c)) (logLeNatAbs (max y c)) := fun x y => by
    rw [← maxIdentity_21 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem maxIdentity_228 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1)
    (hE : w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 ≠ 0) :
    logLeNatAbs (max (univSup_4 D w δ (evalEqZero_3 ζ 2 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (univSup_4 D w δ a) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have e0 := maxIdentity_240 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e1 := maxIdentity_242 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e2 := maxIdentity_190 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e3Impl := maxIdentity_282 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  unfold univSup_4
  rw [univEqMax_9, univEqMax_9]
  have r : max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (max (derivativeInProof_2 D w δ (equivPermLam 1 a))
      (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (derivativeInProof_2 D w δ (equivPermLam 3 a)))) =
      max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (max (derivativeInProof_2 D w δ (equivPermLam 3 a))
      (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (derivativeInProof_2 D w δ (equivPermLam 1 a)))) := by ac_rfl
  rw [r]
  exact maxIdentity_70 hE e0 e1 e2 e3Impl

theorem maxIdentity_182 (hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (_hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, false))) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) a) (S.finsuppStrictBound 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hA := S.ap d
  have detFinThree_18 := powBoundInProof_1441 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨hE0, hfl⟩ := maxDistinct_4 S a z X hz hs hB d h0 m0
  have hClosedBallMembership : X ≠ 0 := hB.1
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [twoNeZeroSizeEq S d]; exact mul_ne_zero hw2Impl (pow_ne_zero 2 hE0)
  have hc' : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero hw2Impl hClosedBallMembership
  have hl : logLeNatAbs (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) ≤
      logLeNatAbs (S.finsuppStrictBound 2 * X) := by
    rw [twoNeZeroSizeEq S d, mulBoundInProof_5 hw2Impl (pow_ne_zero 2 hE0), mulBoundInProof_5 hw2Impl hClosedBallMembership, pow_two, mulBoundInProof_5 hE0 hE0]
    linarith
  have hch : subMemSubmodule a (algebraMap K F z) (2, false) = evalEqZero_3 (algebraMap K F z) 2 a := by
    simp [subMemSubmodule, resultantIffRoots]
  rw [hch]
  cases s
  · have hq' : firstPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact maxIdentity_198 hc hc' hl
      (maxIdentity_228 D (S.w d) (S.δ d) h2 hA _ hζ aevalMvPolynomial_21 detFinThree_18 a hs           hq' hc)
  · have hsa : SubMatrixRelEqCases D (existsFrameFlat a) := by
      have e : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : evalEqZero_3 (algebraMap K F z) 2 (existsFrameFlat a) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : subMemSubmodule a (algebraMap K F z) (2, true) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      simp [subMemSubmodule, resultantIffRoots]
    have hq' : firstPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) 2 (existsFrameFlat a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, hnuImpl⟩ := univSupIdentity_12 D (S.w d) (S.δ d) a
    have hc2Impl : S.w d 2 * max (maxWronskianRatio D (S.w d) (existsFrameFlat a)) (maxScaledMinorRatio D (S.w d) (S.δ d) (existsFrameFlat a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := maxIdentity_228 D (S.w d) (S.δ d) h2 hA _ hζ aevalMvPolynomial_21 detFinThree_18 (existsFrameFlat a) hsa hq' hc2Impl
    rw [hf, (univSupIdentity_12 D (S.w d) (S.δ d) (evalEqZero_3 (algebraMap K F z) 2 a)).2.2, hep, hjm, hnuImpl] at key
    exact maxIdentity_198 hc hc' hl key

theorem maxIdentity_257 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (minpolyIdentity : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dite_eq_right h0, dite_eq_right (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have mvPolynomialInProof_20 : padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) minpolyIdentity.choose) := by
    unfold padicIntIffValuation
    rw [dite_eq_right hd, dite_eq_left minpolyIdentity]
  have hB0 := maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [aIdentity_140] at hB0
  rw [e0, mvPolynomialInProof_20, ← hB0]
  have hq := minpolyIdentity.choose_spec
  generalize minpolyIdentity.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [univSupIdentity_11 D (S.w d) (S.δ d) a _ i s]
  have matrixEqInr_5 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases matrixEqInr_5 with rfl | rfl | rfl
  · rw [aIdentity_140]
  · rw [univSupIdentity_6 D (S.w d) (S.δ d) a _ hs s hq]
  · exact maxIdentity_182 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end submoduleInProof_397

theorem submoduleInProof_397 : submoduleInProof_22 ForAllDataMaxCondition := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [submoduleInProof_397.twoNeZeroSizeEq S d]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hζ hs
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have argumentInProof := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases intermediateFieldFrame : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, hq0Impl⟩ := intermediateFieldFrame
    obtain ⟨s1, hs1⟩ := argumentInProof i0 ⟨t0, hq0Impl⟩
    have e0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.1
    have mvPolynomialInProof_20 := ((carrierInProof_16 (i0, s1)).2 hs1).2.1
    by_cases D0Impl : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        submoduleInProof_397.DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
    · by_cases Dd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
          submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
      · obtain ⟨⟨i1Impl, t1⟩, r1, d1⟩ := D0Impl
        obtain ⟨⟨i2Impl, t2⟩, r2, d2⟩ := Dd
        have f1 : i1Impl = i0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.2 (i1Impl, t1) r1
        have f2 : i2Impl = i0 := ((carrierInProof_16 (i0, s1)).2 hs1).2.2 (i2Impl, t2) r2
        rw [((hC0Impl (i1Impl, t1)).2 r1).2.1, ((carrierInProof_16 (i2Impl, t2)).2 r2).2.1, submoduleInProof_397.nonnegativeIdentity_6,
          submoduleInProof_397.nonnegativeIdentity_6, ite_eq_left d1, ite_eq_left d2, f1, f2]
        exact submoduleInProof_397.maxIdentity_194 (submoduleInProof_397.nonnegativeInProof_3 S a _ d i0 t2 t1)
      · exact submoduleInProof_397.maxIdentity_227 hR hC hT S a z X hz hs hB d ⟨(i0, t0), hq0Impl⟩
          (fun h => Dd (h.mp D0Impl))
    · by_cases Dd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
          submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
      · exact submoduleInProof_397.maxIdentity_227 hR hC hT S a z X hz hs hB d ⟨(i0, t0), hq0Impl⟩
          (fun h => D0Impl (h.mpr Dd))
      · have n0 : ¬ submoduleInProof_397.DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i0, t0)) :=
          fun h => D0Impl ⟨_, hq0Impl, h⟩
        have nd : ¬ submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i0, s1)) :=
          fun h => Dd ⟨_, hs1, h⟩
        rw [e0, mvPolynomialInProof_20, submoduleInProof_397.nonnegativeIdentity_6, submoduleInProof_397.nonnegativeIdentity_6, ite_eq_right n0, ite_eq_right nd,
          submoduleInProof_397.univSupIdentity_11 D (S.w d) (S.δ d) a _ i0 s1,
          submoduleInProof_397.univSupIdentity_11 D S.finsuppStrictBound S.δ0 a _ i0 t0]
        exact submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, hq0Impl⟩) (fun q r h => D0Impl ⟨q, r, h⟩)
  · by_cases mvPowerSeries : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · exact submoduleInProof_397.maxIdentity_141 hR hC hT S a z X hz hs hB d intermediateFieldFrame mvPowerSeries
    · have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
          if h : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 then
            univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) h.choose) else univSup_4 D S.finsuppStrictBound S.δ0 a := by
        unfold padicIntIffValuation; rw [dite_eq_right intermediateFieldFrame]
      have mvPolynomialInProof_20 : padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 then
            univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) h.choose) else univSup_4 D (S.w d) (S.δ d) a := by
        unfold padicIntIffValuation; rw [dite_eq_right mvPowerSeries]
      by_cases M0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
      · have AlgebraicNumbersMatrixIntermediate : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, submoduleInProof_397.oneStrictBound_86 S d _ M0.choose_spec⟩
        have submoduleEqM : AlgebraicNumbersMatrixIntermediate.choose = M0.choose :=
          submoduleInProof_397.qIdentity_28 (S.w d) a _ hζ hs _ _ AlgebraicNumbersMatrixIntermediate.choose_spec
            (submoduleInProof_397.oneStrictBound_86 S d _ M0.choose_spec)
        rw [e0, mvPolynomialInProof_20, dite_eq_left M0, dite_eq_left AlgebraicNumbersMatrixIntermediate, submoduleEqM]
        exact submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨intermediateFieldFrame, Or.inl M0.choose_spec⟩) (fun q r _ => intermediateFieldFrame ⟨q, r⟩)
      · by_cases AlgebraicNumbersMatrixIntermediate : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
        · exact submoduleInProof_397.maxIdentity_257 hR hC hT S a z X hz hs hB d intermediateFieldFrame mvPowerSeries
            (fun q h => M0 ⟨q, h⟩) AlgebraicNumbersMatrixIntermediate
        · rw [e0, mvPolynomialInProof_20, dite_eq_right M0, dite_eq_right AlgebraicNumbersMatrixIntermediate]
          have := submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨intermediateFieldFrame, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => intermediateFieldFrame ⟨q, r⟩)
          rwa [submoduleInProof_397.aIdentity_140] at this

end Arithmetic.FourTermEighthPowers
end
end
