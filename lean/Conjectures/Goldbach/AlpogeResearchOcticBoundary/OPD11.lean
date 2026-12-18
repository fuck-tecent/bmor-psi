import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD10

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
namespace MaxMaxMaxCommPosbTheory

theorem submoduleInProof_559 {F : Type} [Field F] (u a p ρ submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
        p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
        p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
          ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
          (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
          2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
          (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) + (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) -
          (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
              (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) + (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) -
              (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) ^ 2 * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) ^ 2 +
              ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) +
              (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4) +
            (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) +
                (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4) ^ 2 +
            ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (((submoduleInProof_24 / u ^ 4) -
                (uniformPointsIffValuationSubring / u ^ 4)) * (IsOpenConvexCondition / u ^ 4) + ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (uniformPointsIffValuationSubring / u ^ 4)) +
            2 * ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
                (IsOpenConvexCondition / u ^ 4)) * (uniformPointsIffValuationSubring / u ^ 4) * (IsOpenConvexCondition / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem equivPermLeMax_7 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (he : ¬ firstPairValuationRatio w c < 1) :
    (maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (weightedWronskianRatio D w c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, hNeInProof, -, -⟩ := hs
  have hZImpl : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c := by
    have h := hr
    unfold ToMultisetCondition at h
    rwa [ite_eq_right he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := hZImpl
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have hn0Impl : 0 < maxCoordinateValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (hNeInProof 0))) (hle 0)
  have hnz : maxCoordinateValuation w c ≠ 0 := hn0Impl.ne'
  have hMaxEqDivLtOne : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [firstPairValuationRatio, div_lt_one₀ hn0Impl]; exact h)
  have hMaxEqDivEqOneIffEq : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := finCasesAcRflEq_2 w c 2
    have e1 : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
      rw [firstPairValuationRatio, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio eighthPowerDifference at h
    rwa [div_lt_one₀ (pow_pos hn0Impl 8)] at h
  obtain ⟨h0, h1⟩ := ltTrichotomyExfalsoEq_2 w _ _ _ hMaxEqDivLtOne hbe
  have hSubEqMvPolynomial : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := ltTrichotomyExfalsoEq_2 w _ _ _ hMaxEqDivEqOneIffEq hSubEqMvPolynomial
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h8Impl := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at h8Impl
    linear_combination (1 / 8 : F) * h8Impl
  have hm0 : scaledDifferentialMinor D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [scaledDifferentialMinor, succAboveIdentity_8]; rfl
  have hm2Impl : scaledDifferentialMinor D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [scaledDifferentialMinor, succAboveIdentity_8]; rfl
  obtain ⟨ρ, hNatDegreeStrictBound_2⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * maxCoordinateValuation w c ^ 8 := by rw [hNatDegreeStrictBound_2]; exact (hR K F w δ h2 hap).1 c heq
  have hE := powIdentity_745 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (scaledDifferentialMinor D δ c 0) (scaledDifferentialMinor D δ c 2) ρ heq hd hm0 hm2Impl hNatDegreeStrictBound_2
  have c0 : c 0 ≠ 0 := hNeInProof 0
  have c2 : c 2 ≠ 0 := hNeInProof 2
  have hdiff : equivPerm_6 D δ c - equivPerm_8 D δ c = (c 2 ^ 14 * (scaledDifferentialMinor D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold equivPerm_6 equivPerm_8 eighthPowerDifference coordinateWronskian
    field_simp
  rw [hE, submoduleInProof_559 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c) =
      w (2 * ((c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14 = maxCoordinateValuation w c * maxCoordinateValuation w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (maxCoordinateValuation w c * maxCoordinateValuation w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have hPowBound_90 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (scaledDifferentialMinor D δ c 0) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have hmn : scaledMinorValuationRatio D w δ c 0 ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)
    have e : w (scaledDifferentialMinor D δ c 0) = scaledMinorValuationRatio D w δ c 0 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) ≤ maxWronskianRatio D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos hn0Impl 10)]
    calc maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 0) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ maxWronskianRatio D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hn0Impl 2)]; exact hPowBound_90
  have hLamBound_4 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hn0Impl 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos hn0Impl 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have hW1Impl : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have heImpl := submoduleLeMax_4 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := submoduleInProof_613 w _ _ _ _ _ _ _ (maxWronskianRatio D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' hLamBound_4
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) heImpl (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hMaxEqDivLtOne, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, hW1Impl, mul_one]; exact hc
    have hEquivPermIdentity_2 : eighthPowerGapRatio w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold eighthPowerGapRatio eighthPowerDifference
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have hExpIdentity_7 : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold weightedWronskianRatio
      rw [hem, hEquivPermIdentity_2, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [hExpIdentity_7, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem powIdentity_679 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 1 = c 1 ^ 7 * scaledDifferentialMinor D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * coordinateWronskian D c 2 3 := by
  have subNeZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have e12Impl : (1 : Fin 4).succAbove 2 = 3 := rfl
  have mulIdentity_22 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hPermIdentity : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hPowEqLinearCombination : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    subNeZero, e11, e12Impl, mulIdentity_22, hPermIdentity, hPowEqLinearCombination]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem equivPermEqPow_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDifferentialMinor D δ c 1 ^ 2 + coordinateWronskian D c 2 3 *
      (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14 := by
  have subNeZero_2 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have subNeZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have e12Impl : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, subNeZero_2, e21, e22, subNeZero, e11, e12Impl]

theorem equivPermEqPow_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) =
      -(coordinateWronskian D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * scaledDifferentialMinor D δ c 0 + coordinateWronskian D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := powIdentity_679 D δ c heq hd
  rw [equivPermEqPow_5, equivPerm_6]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := scaledDifferentialMinor D δ c 0
  set m1 := scaledDifferentialMinor D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + coordinateWronskian D c 2 3 * (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + coordinateWronskian D c 2 3 * (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [coordinateWronskian] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem powIdentity_935 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powBoundInProof_1705 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (hMulLeQ_2 : w 2 * u ≤ Q) (hAevalEqZero_3 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have hE2Impl : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG hE2Impl hrel
  have hAsIdealIff : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have aevalInProof_82 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have squarefreeInProof_10 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have hGt_9 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) aevalInProof_82
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, hE2Impl]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans hMulLeQ_2) (not_le.mpr hlt)
  have hGLeLam : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ aevalInProof_82
    · rw [map_mul]; exact mul_le_mul' hGt_9 hd
  have hMulEqBy_194 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left hMulLeQ_2 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans hMulEqBy_194) hGLeLam
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * hE2Impl
  rw [hK]
  have hCardIdentity_14 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (hGLeLam.trans (mul_le_mul_left hAevalEqZero_3 u)) _
  have hprodImpl : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel hCardIdentity_14)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hMulLeQ_2 u) u) u) _
  have aevalPderiv_5 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ hAsIdealIff) aevalInProof_82) aevalInProof_82
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ aevalInProof_82) squarefreeInProof_10) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' hGLeLam hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) aevalInProof_82) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) aevalInProof_82) (Valuation.map_add_le _ hAsIdealIff aevalInProof_82)
  refine Valuation.map_add_le _ hprodImpl ?_
  rw [map_mul]; exact mul_le_mul_right aevalPderiv_5 _

theorem powIdentity_1024 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_448 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_1126 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_858 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_787 (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_1032 (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_695 (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem equivPermLeMax_9 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (he : ¬ firstPairValuationRatio w c < 1) :
    (maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (weightedWronskianRatio D w c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hd := powIdentity_935 D c heq
  have hk := equivPermEqPow_13 D δ c heq hd (hNeInProof 0) (hNeInProof 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [ToMultisetCondition, ite_eq_right he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof i)
  have hn0Impl : 0 < maxCoordinateValuation w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < maxCoordinateValuation w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k hn0Impl.ne')
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 :=
    le_antisymm ((div_le_one₀ hn0Impl).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := (div_eq_one_iff_eq hn0Impl.ne').mp hUnfoldIdentity_7
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    rwa [eighthPowerGapRatio, eighthPowerDifference, div_lt_one₀ (hnk 8)] at h
  have swapApplyDef : w (c 0) = maxCoordinateValuation w c := by
    by_contra h
    have hlt : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = maxCoordinateValuation w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have h8Impl : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h8Impl hbe.ne
  have hH1NeZero : w (c 1) = maxCoordinateValuation w c := by
    by_contra h
    have hlt : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 1) h
    have h8Impl : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, swapApplyDef]
      rw [Valuation.map_pow, Valuation.map_pow, swapApplyDef]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h8Impl hbe.ne
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (scaledDifferentialMinor D δ c 0) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have h : scaledMinorValuationRatio D w δ c 0 ≤ maxWronskianRatio D w c :=
      (Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [scaledMinorValuationRatio, div_le_iff₀ (hnk 3)] at h
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordinateValuation w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have hMulLeQ_2 : w 2 * maxCoordinateValuation w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have hAevalEqZero_3 : Q ≤ maxCoordinateValuation w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (hc4Impl 0) (hc4Impl 1)) ?_
    calc w 2 * maxCoordinateValuation w c ^ 4 ≤ 1 * maxCoordinateValuation w c ^ 4 := mul_le_mul_left hEquivEqBy _
      _ = maxCoordinateValuation w c ^ 4 := one_mul _
  have hEvalIdentity_2 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := powBoundInProof_1705 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (hc4Impl 0) (hc4Impl 1) (hc4Impl 2) (hc4Impl 3) hEquivEqBy hPQ hMulLeQ_2 hAevalEqZero_3 hEvalIdentity_2
  have hbbImpl : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [hbbImpl] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = maxWronskianRatio D w c := ⟨_, rfl⟩
  rw [← hT] at hplImpl hm0
  have hA : w (2 * c 1 ^ 7 * H * scaledDifferentialMinor D δ c 0) ≤ w 2 * T * Q * maxCoordinateValuation w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, hH1NeZero]
    calc w 2 * maxCoordinateValuation w c ^ 7 * w H * w (scaledDifferentialMinor D δ c 0) ≤
          w 2 * maxCoordinateValuation w c ^ 7 * (Q * maxCoordinateValuation w c ^ 4) * (T * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * maxCoordinateValuation w c ^ 14 := powIdentity_1024 _ _ _ _
  have hB : w (coordinateWronskian D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * maxCoordinateValuation w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * maxCoordinateValuation w c ^ 2 * (w 2 * (Q * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4)) :=
          mul_le_mul' (hplImpl 2 3) hX
      _ = w 2 * T * Q * maxCoordinateValuation w c ^ 14 := powIdentity_448 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * maxCoordinateValuation w c ^ 2 * (w 2 * T * Q * maxCoordinateValuation w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (hplImpl 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, swapApplyDef, hH1NeZero] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc maxCoordinateValuation w c ^ 16 * (maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4) = maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14 * x :=
          powIdentity_1126 _ _
      _ ≤ T * maxCoordinateValuation w c ^ 2 * (w 2 * T * Q * maxCoordinateValuation w c ^ 14) := hY
      _ = maxCoordinateValuation w c ^ 16 * (w 2 * T * T * Q) := powIdentity_858 _ _ _ _
  have hsq : (maxCoordinateValuation w c * x) ^ 2 * maxCoordinateValuation w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (maxCoordinateValuation w c * x) ^ 2 * maxCoordinateValuation w c ^ 8 = (maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4) ^ 2 := by
          rw [mul_pow _ (maxCoordinateValuation w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordinateValuation w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), powIdentity_787]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have h2InProof_4 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, hH1NeZero]; exact hc
    have hbeqImpl : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left h2InProof_4]
    have hPowIdentity_658 : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [eighthPowerGapRatio, eighthPowerDifference, div_mul_cancel₀ _ (hnk 8).ne', hbeqImpl]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hPowIdentity_658
      exact mul_ne_zero hP0 hP0 hPowIdentity_658.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have hByIdentity_867 : w 4 ≤ eighthPowerGapRatio w c := by
      rw [eighthPowerGapRatio, eighthPowerDifference, le_div_iff₀ (hnk 8), h4, hbeqImpl, powIdentity_695]
      exact mul_le_mul' hc.le hc.le
    have hExpIdentity_7 : weightedWronskianRatio D w c = T ^ 4 * eighthPowerGapRatio w c := by
      rw [weightedWronskianRatio, hUnfoldIdentity_7, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left hByIdentity_867, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hNbNonneg]
    rw [powIdentity_1032 _ _ _ _ _ hPowIdentity_658, ← hExpIdentity_7]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem unfoldMatrixEq_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem valueNeZero_494 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : maxCoordinateValuation w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem subLeMax_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
  have hn := valueNeZero_494 S.finsuppStrictBound c hb
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.finsuppStrictBound (coordinateWronskian D c 0 1) = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have e3Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 3 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := pow_succ' (maxCoordinateValuation S.finsuppStrictBound c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.finsuppStrictBound (c i) * S.finsuppStrictBound (coordinateWronskian D c j l) ≤
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    intro i hi j l
    have hc : S.finsuppStrictBound (c i) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.finsuppStrictBound (c i) * S.finsuppStrictBound (coordinateWronskian D c j l)
        ≤ (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := mul_le_mul' hc (hplImpl j l)
      _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by rw [e3Impl]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have factorialBound : S.finsuppStrictBound (c 3) * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    calc S.finsuppStrictBound (c 3) * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by rw [e3Impl]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := subLeMax_17 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le factorialBound (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem equivPermLeMax_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c)
    (hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤ S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound c ^ 3)
    (hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0) = M * maxCoordinateValuation S.finsuppStrictBound c ^ 3) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * M) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold equivPerm_6; rw [← powEqAdd_23]; ring
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0)) / maxCoordinateValuation S.finsuppStrictBound c ^ 7)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * M) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) / maxCoordinateValuation S.finsuppStrictBound c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have e7Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), e7Impl]
        ac_rfl

theorem equivPermLeMax_17 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c)
    (hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤ S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound c ^ 3) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c = c 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold equivPerm_8; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  have h0 : S.finsuppStrictBound (c 0) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (S.finsuppStrictBound 8 * E *
          max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hPowEqPowLePowRight_27 : maxCoordinateValuation S.finsuppStrictBound c ^ 14 =
            maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hPowEqPowLePowRight_27]
        ac_rfl

theorem maxIdentity_258 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h2 : S.finsuppStrictBound 16 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) x0) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) x0) := by
  have hb := hs.ne 0
  have hn := valueNeZero_494 S.finsuppStrictBound c hb
  obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 S.finsuppStrictBound c hb he
  obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq S.finsuppStrictBound c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analyticAtInProof
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := subLeMax_38 S d c hb
  have t := iffKeyFinCases S d c hs.eq hb he
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have hfin : S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) ≤ x0 := by
    have hMDivisibility : S.finsuppStrictBound 64 = S.finsuppStrictBound 8 * S.finsuppStrictBound 8 := by rw [← map_mul]; norm_num
    have expInProof_148 : S.finsuppStrictBound 16 = S.finsuppStrictBound 8 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [expInProof_148]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [hMDivisibility, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have mvPolynomialInProof : equivPermLam 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [mvPolynomialInProof] at t0 t2 ⊢
    refine maxIdentity_127 S d c x0 t0 t2 (fun h => absurd h analyticAtInProof.ne)
      (fun _ => (equivPermLeMax_17 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have k2Impl : equivPermLam 2 c = existsFrameFlat c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [k2Impl] at t0 t2 ⊢
    have nb : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := finCasesAcRflEq_2 S.finsuppStrictBound c 2
    have h0Impl : S.finsuppStrictBound (existsFrameFlat c 0) = maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) := by rw [nb]; exact e2
    have hu' : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) (existsFrameFlat c) 0 - scaledDifferentialMinor D S.δ0 (existsFrameFlat c) 0) ≤
        S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 3 := by
      rw [unfoldMatrixEq_12, unfoldMatrixEq_12, nb]; exact hu
    have hm' : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (existsFrameFlat c) 0) =
        scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 3 := by
      rw [unfoldMatrixEq_12, nb]; unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine maxIdentity_127 S d (existsFrameFlat c) x0 t0 t2
      (fun _ => (equivPermLeMax_18 S d (existsFrameFlat c) E _ h0Impl hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) analyticAtInProof.ne) (fun h _ => absurd h0Impl h)

theorem powIdentity_861 (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem mulLePow_145 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [powIdentity_861]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem mulStrictBound_45 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem eLtM {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem mulLtPow_7 {a E M x0 mu r B : Γ} (hmuImpl : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl hmuImpl) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem addLePow_228 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (hmuImpl : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have hMapMulIdentity_9 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have hPowEqPowAdd_2 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have e8 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := addLeMax_50 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [hPowEqPowAdd_2]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le hmuImpl
          _ = v 64 * E ^ 2 := by rw [hMapMulIdentity_9, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have e7Impl : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), e7Impl]
          ac_rfl
  · right
    push Not at hA
    have hO' := hO hA
    have hq0Impl : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at hO'
      exact absurd hO' (not_lt_of_ge zero_le)
    have hMulEqBy_166 : v 4 * E < M := by
      have hmu1 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le hmuImpl
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le hmu1
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [e8, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right hMulEqBy_166 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have hMulLtN : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have hPowEqMapMul : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact hO'
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left hPowEqMapMul, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr hq0Impl)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hMulLtN) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem maxIdentity_137 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (dualNumberDir toOverBaseChange : F)
    (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0 ∨ S.finsuppStrictBound (dualNumberDir - toOverBaseChange) < S.finsuppStrictBound toOverBaseChange) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rcases h with h | h
  · exact maxIdentity_256 S d c x0 _ _ h
  · rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir)),
      Valuation.map_eq_of_sub_lt S.finsuppStrictBound h]

theorem analyticAtFinCasesLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio w c < 1) :
    w (c 0) < maxCoordinateValuation w c ∧ w (c 1) < maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 w c (hs.ne 0) he
  obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analyticAtInProof
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨analyticAtInProof, l1, e2, e3Impl⟩

theorem mulLePow_141 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : maxCoordinateValuation w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * maxCoordinateValuation w c) ∧ w (c 0) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c ∧
    (∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
    w (coordinateWronskian D c 1 0) ≤ firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem equivPermBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h2 : S.finsuppStrictBound 2 < 1)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h4 : S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c *
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 3 ≤ x0 ^ 2) :
    maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) * S.finsuppStrictBound (equivPerm_8 D (S.δ d) (equivPermLam 1 c) - equivPerm_8 D S.δ0 (equivPermLam 1 c)) ≤ x0 ∨
      S.finsuppStrictBound (equivPerm_8 D (S.δ d) (equivPermLam 1 c) - equivPerm_8 D S.δ0 (equivPermLam 1 c)) <
        S.finsuppStrictBound (equivPerm_8 D S.δ0 (equivPermLam 1 c)) := by
  obtain ⟨analyticAtInProof, -, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analyticAtInProof)
  obtain ⟨toAffinePoint, b0Impl, b1Impl, bp, hDetFinThree_45⟩ := mulLePow_141 D S.finsuppStrictBound c hn
  rw [finCasesAcRflEq_2]
  obtain ⟨b, hb⟩ : ∃ b, b = equivPermLam 1 c := ⟨_, rfl⟩
  rw [← hb]
  have mvPolynomialInProof : b 0 = c 1 := by rw [hb]; rfl
  have k1Impl : b 1 = c 0 := by rw [hb]; rfl
  have k2Impl : b 2 = c 3 := by rw [hb]; rfl
  have k3 : b 3 = c 2 := by rw [hb]; rfl
  have invPosCastPosLt : coordinateWronskian D b 0 1 = coordinateWronskian D c 1 0 := by rw [hb]; rfl
  have addIdentity_62 : coordinateWronskian D b 0 3 = coordinateWronskian D c 1 2 := by rw [hb]; rfl
  have hNonnegativeEqKey : coordinateWronskian D b 1 3 = coordinateWronskian D c 0 2 := by rw [hb]; rfl
  set n := maxCoordinateValuation S.finsuppStrictBound c with hnd
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have T1 : S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ E * n ^ 3 :=
    mulLePow_145 (toAffinePoint 2) hDetFinThree_45 (by rw [one_mul]; exact le_max_left _ _)
  have T2Impl : S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 1 2) ≤ E * n ^ 3 :=
    mulLePow_145 b0Impl (bp 1 2) (le_max_right _ _)
  have SpanBoundArithmeticActionCondition : S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2) ≤ E * n ^ 3 :=
    mulLePow_145 b1Impl (bp 0 2) (le_max_right _ _)
  have hdm := subLeMax_17 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, k3, invPosCastPosLt, k1Impl, addIdentity_62, mvPolynomialInProof, hNonnegativeEqKey] at hdm
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) ≤ S.finsuppStrictBound 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 T2Impl) SpanBoundArithmeticActionCondition))
  have hEquivPermEqPow_2 : equivPerm_8 D (S.δ d) b - equivPerm_8 D S.δ0 b = b 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) *
        ((scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) + 2 * scaledDifferentialMinor D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold equivPerm_8; ring
  have detEqZero : equivPerm_8 D S.δ0 b = (b 0 ^ 7 * scaledDifferentialMinor D S.δ0 b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)) / b 2 ^ 14 := rfl
  rw [hEquivPermEqPow_2, detEqZero]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c ≤ 1 := he.le
  have hPowIdentity_933 : (S.finsuppStrictBound (c 1) / n) ^ 7 ≤ firstPairValuationRatio S.finsuppStrictBound c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr b1Impl) 7
  have hq : S.finsuppStrictBound (b 0 ^ 7) = (S.finsuppStrictBound (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, mvPolynomialInProof, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.finsuppStrictBound (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, k2Impl, e3Impl]
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine addLePow_228 S.finsuppStrictBound h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (hPowIdentity_933.trans (pow_le_one₀ zero_le hUnfoldIdentity_7)) hu hm h1 fun hx => ?_
  have hMulEqMapMul_11 : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 = S.finsuppStrictBound 256 := by rw [← map_mul]; norm_num
  have h4Impl : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c * E ^ 3 ≤ x0 ^ 2 := by
    rw [hMulEqMapMul_11]; exact h4
  have hlt := mulLtPow_7 hPowIdentity_933 h4Impl hx
  have hbe : S.finsuppStrictBound (eighthPowerDifference b) ≤ n ^ 8 := by
    unfold eighthPowerDifference
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, mvPolynomialInProof]; exact pow_le_pow_left₀ zero_le ((toAffinePoint _).trans (one_mul n).le) 8
    · rw [map_pow, k1Impl]; exact pow_le_pow_left₀ zero_le ((toAffinePoint _).trans (one_mul n).le) 8
  have hsum : S.finsuppStrictBound (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, k2Impl, e3Impl, k3, invPosCastPosLt, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, mvPolynomialInProof, hNonnegativeEqKey, mul_assoc]
      exact mul_le_mul' hbe SpanBoundArithmeticActionCondition
  have hP : S.finsuppStrictBound (coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)) ≤
      maxWronskianRatio D S.finsuppStrictBound c * E * n ^ 13 := by
    rw [map_mul]
    calc S.finsuppStrictBound (coordinateWronskian D b 1 3) * S.finsuppStrictBound (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)
        ≤ maxWronskianRatio D S.finsuppStrictBound c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [hNonnegativeEqKey]; exact bp 0 2) hsum
      _ = maxWronskianRatio D S.finsuppStrictBound c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.finsuppStrictBound (b 0 ^ 7) * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) ^ 2 =
      (S.finsuppStrictBound (c 1) / n) ^ 7 * (S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem equivPermBound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ) (h2 : S.finsuppStrictBound 2 < 1)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h3 : S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ x0 ^ 2) :
    maxCoordinateValuation S.finsuppStrictBound (equivPermLam 3 c) * S.finsuppStrictBound (equivPerm_6 D (S.δ d) (equivPermLam 3 c) - equivPerm_6 D S.δ0 (equivPermLam 3 c)) ≤ x0 ∨
      S.finsuppStrictBound (equivPerm_6 D (S.δ d) (equivPermLam 3 c) - equivPerm_6 D S.δ0 (equivPermLam 3 c)) <
        S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam 3 c)) := by
  obtain ⟨analyticAtInProof, -, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analyticAtInProof)
  obtain ⟨toAffinePoint, b0Impl, b1Impl, bp, hDetFinThree_45⟩ := mulLePow_141 D S.finsuppStrictBound c hn
  rw [finCasesAcRflEq_2]
  obtain ⟨b, hb⟩ : ∃ b, b = equivPermLam 3 c := ⟨_, rfl⟩
  rw [← hb]
  have mvPolynomialInProof : b 0 = c 3 := by rw [hb]; rfl
  have k1Impl : b 1 = c 2 := by rw [hb]; rfl
  have k2Impl : b 2 = c 1 := by rw [hb]; rfl
  have k3 : b 3 = c 0 := by rw [hb]; rfl
  have nonnegativeIdentity_3 : coordinateWronskian D b 1 2 = coordinateWronskian D c 2 1 := by rw [hb]; rfl
  have hNonnegativeEqKey : coordinateWronskian D b 1 3 = coordinateWronskian D c 2 0 := by rw [hb]; rfl
  have hNonnegativeEqLeMaxRight : coordinateWronskian D b 2 3 = coordinateWronskian D c 1 0 := by rw [hb]; rfl
  set n := maxCoordinateValuation S.finsuppStrictBound c with hnd
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have T1 : S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ E * n ^ 3 :=
    mulLePow_145 (toAffinePoint 2) hDetFinThree_45 (by rw [one_mul]; exact le_max_left _ _)
  have T2Impl : S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 2 1) ≤ E * n ^ 3 :=
    mulLePow_145 b0Impl (bp 2 1) (le_max_right _ _)
  have SpanBoundArithmeticActionCondition : S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) ≤ E * n ^ 3 :=
    mulLePow_145 b1Impl (bp 2 0) (le_max_right _ _)
  have hdm := subLeMax_17 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, k3, nonnegativeIdentity_3, k2Impl, hNonnegativeEqKey, k1Impl, hNonnegativeEqLeMaxRight] at hdm
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) ≤ S.finsuppStrictBound 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T2Impl SpanBoundArithmeticActionCondition) T1))
  have hEquivPermEqPow_2 : equivPerm_6 D (S.δ d) b - equivPerm_6 D S.δ0 b = 1 *
      ((scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) *
        ((scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) + 2 * scaledDifferentialMinor D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold equivPerm_6; ring
  have detEqZero : equivPerm_6 D S.δ0 b = (1 * scaledDifferentialMinor D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / b 0 ^ 7 := by
    unfold equivPerm_6; ring
  rw [hEquivPermEqPow_2, detEqZero]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.finsuppStrictBound (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.finsuppStrictBound (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, mvPolynomialInProof, e3Impl]
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine addLePow_228 S.finsuppStrictBound h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have hMulEqMapMul_11 : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 = S.finsuppStrictBound 256 := by rw [← map_mul]; norm_num
  have h3Impl : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 * E ^ 4 ≤ x0 ^ 2 := by rw [hMulEqMapMul_11]; exact h3
  have coreInProof_94 := eLtM h3Impl (by rwa [one_mul] at hx)
  have hAddBound_21 : E * n ^ 3 < S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right coreInProof_94 hn3
  rw [← hm] at hAddBound_21
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, k1Impl, k2Impl, hNonnegativeEqKey, hNonnegativeEqLeMaxRight]
  calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
      = (S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)) * (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 SpanBoundArithmeticActionCondition
    _ < S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) := mulStrictBound_45 hAddBound_21

theorem maxIdentity_278 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h3 : S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c *
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) x0) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) x0) := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  rcases hk with rfl | rfl
  · have t0 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 1 0
    have t2 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.finsuppStrictBound (equivPermLam 1 c 0) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) := by
      rw [finCasesAcRflEq_2]; exact l1.ne
    have y2 : S.finsuppStrictBound (equivPermLam 1 c 2) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) := by
      rw [finCasesAcRflEq_2]; exact e3Impl
    unfold derivativeInProof_2
    rw [ite_eq_right n0, ite_eq_right (mt t0.mp n0), ite_eq_left y2, ite_eq_left (t2.mpr y2)]
    exact maxIdentity_137 S d _ x0 _ _ (equivPermBound_3 S d c hs he x0 h2 h1 h4)
  · have t0 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 3 0
    have y0Impl : S.finsuppStrictBound (equivPermLam 3 c 0) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 3 c) := by
      rw [finCasesAcRflEq_2]; exact e3Impl
    unfold derivativeInProof_2
    rw [ite_eq_left y0Impl, ite_eq_left (t0.mpr y0Impl)]
    exact maxIdentity_137 S d _ x0 _ _ (equivPermBound S d c hs he x0 h2 h1 h3)

theorem ltTrichotomyMaxEqRightEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h8Impl, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem xLeY_23 (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem unfoldValuationEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]

theorem powBoundOneBound_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (k : Fin 4) : SubMatrixRelEqCases D (equivPermLam k c) := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat, hNeInProof]
  · fin_cases k
    · exact ⟨oneMemPow, powBoundInProof, oneBound⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow h.symm, fun h => powBoundInProof (by linear_combination heq + h),
        fun h => oneBound (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq + h), fun h => powBoundInProof h.symm,
        fun h => oneBound (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq - h),
        fun h => powBoundInProof (by linear_combination heq - h),
        fun h => oneBound (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem equivPermIdentity_23 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (eighthPowerDifference (equivPermLam k c)) = w (eighthPowerDifference c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem nonnegativeIdentity_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : pairedWronskianRatio D w (equivPermLam k c) = pairedWronskianRatio D w c := by
  unfold pairedWronskianRatio
  rw [finCasesAcRflEq_2]
  congr 1
  fin_cases k
  · rfl
  · show max (w (coordinateWronskian D c 1 0)) (w (coordinateWronskian D c 3 2)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    rw [unfoldValuationEq_5 D w c 0 1, unfoldValuationEq_5 D w c 2 3]
  · show max (w (coordinateWronskian D c 2 3)) (w (coordinateWronskian D c 0 1)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    exact max_comm _ _
  · show max (w (coordinateWronskian D c 3 2)) (w (coordinateWronskian D c 1 0)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    rw [unfoldValuationEq_5 D w c 2 3, unfoldValuationEq_5 D w c 0 1, max_comm]

theorem maxIdentity_80 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D S.finsuppStrictBound S.δ0 c) (he : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1)
    (hnd : ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 c) (X : Γ) (hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) := by
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold ToMultisetCondition at hr'
  rw [ite_eq_right he] at hr'
  obtain ⟨valuationCondition_95, hnb, hnn, hjm⟩ := hr'
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold firstPairValuationRatio; rw [div_lt_one₀ hnpos]; exact hlt
  have hPowEqZeroLtIff : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := finCasesAcRflEq_2 S.finsuppStrictBound c 2
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio at valuationCondition_95
    rw [hPowEqZeroLtIff] at valuationCondition_95
    exact (div_eq_one_iff_eq hn).mp valuationCondition_95
  have hSpanGtDerivation : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    unfold eighthPowerGapRatio at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := ltTrichotomyMaxEqRightEq S.finsuppStrictBound _ _ _ hMaxEqDivLtOne hSpanGtDerivation
  have hPowEqBy_505 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, e3Impl⟩ := ltTrichotomyMaxEqRightEq S.finsuppStrictBound _ _ _ hMaxEqDivEqOneIffEq hPowEqBy_505
  have hallImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3Impl
  have hem : firstPairValuationRatio S.finsuppStrictBound c = 1 := by unfold firstPairValuationRatio; rw [hMaxEqDivLtOne, div_self hn]
  have algebraMapInProof_156 : (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 < X ^ 2 := by
    unfold DisjointSubgroupEquivCondition at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have hEqInProof_61 : S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 ≤ X := xLeY_23 _ _ algebraMapInProof_156.le
  have hExpIdentity_7 : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold maxNonnegative_3
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hByIdentity_183 : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    have e : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * S.finsuppStrictBound 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨hDetFinThree_7, detFinThree_15, hByIdentity_333⟩ := (equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c).1 k
  have hNbNonneg : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) ≠ 0 := by rw [hDetFinThree_7]; exact hn
  have hDetFinThree_19 : ∀ i, S.finsuppStrictBound (equivPermLam k c i) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
    intro i
    rw [hDetFinThree_7]
    fin_cases k <;> fin_cases i <;> exact hallImpl _
  have emb : firstPairValuationRatio S.finsuppStrictBound (equivPermLam k c) = 1 := by
    unfold firstPairValuationRatio; rw [hDetFinThree_19 0, hDetFinThree_19 1, max_self, div_self hNbNonneg]
  have getDInProof_2 : ¬ firstPairValuationRatio S.finsuppStrictBound (equivPermLam k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have hDetFinThree_30 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (equivPermLam k c)) = 1 := by
    have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat (equivPermLam k c)) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) :=
      finCasesAcRflEq_2 S.finsuppStrictBound (equivPermLam k c) 2
    have hM : max (S.finsuppStrictBound (existsFrameFlat (equivPermLam k c) 0)) (S.finsuppStrictBound (existsFrameFlat (equivPermLam k c) 1)) =
        maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
      show max (S.finsuppStrictBound (equivPermLam k c 2)) (S.finsuppStrictBound (equivPermLam k c 3)) = _
      rw [hDetFinThree_19 2, hDetFinThree_19 3, max_self]
    unfold firstPairValuationRatio
    rw [hA, hM, div_self hNbNonneg]
  have hDetFinThree_2 : eighthPowerGapRatio S.finsuppStrictBound (equivPermLam k c) = eighthPowerGapRatio S.finsuppStrictBound c := by
    unfold eighthPowerGapRatio; rw [equivPermIdentity_23 S.finsuppStrictBound c heq k, hDetFinThree_7]
  have depGt_2 : ToMultisetCondition D S.finsuppStrictBound S.δ0 (equivPermLam k c) := by
    unfold ToMultisetCondition
    rw [ite_eq_right getDInProof_2]
    refine ⟨hDetFinThree_30, hDetFinThree_2 ▸ hnb, ?_, ?_⟩
    · rw [nonnegativeIdentity_15, detFinThree_15]; exact hnn
    · rw [hByIdentity_333, detFinThree_15]; exact hjm
  have posb : weightedWronskianRatio D S.finsuppStrictBound (equivPermLam k c) = weightedWronskianRatio D S.finsuppStrictBound c := by
    unfold weightedWronskianRatio; rw [detFinThree_15, hDetFinThree_2, emb, hem]
  have hsbImpl := powBoundOneBound_9 c hs k
  have sizesInProof_6 : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c) *
      max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c)) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (equivPermLam k c)) ≤
      S.finsuppStrictBound 2 * X := by
    rw [detFinThree_15, hByIdentity_333]
    calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c)
        ≤ S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' hByIdentity_183 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.finsuppStrictBound 8 * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul' hByIdentity_183 hEqInProof_61
  obtain ⟨isAdicCompleteIdeal_2, cBImpl, cB'⟩ := equivPermBound_4 S d (equivPermLam k c) (S.finsuppStrictBound 2 * X) sizesInProof_6
  have hMaxBound_6 : max (weightedWronskianRatio D S.finsuppStrictBound (equivPermLam k c)) ((S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, detFinThree_15]; exact max_le hExpIdentity_7 algebraMapInProof_156.le
  have tFImpl : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) *
      S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam k c) - equivPerm_8 D S.δ0 (equivPermLam k c)) ≤ S.finsuppStrictBound 2 * X := by
    refine xLeY_23 _ _ ((equivPermLeMax_7 hR D S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hsbImpl depGt_2 getDInProof_2).trans ?_)
    rw [mul_pow (S.finsuppStrictBound 2) X]; exact mul_le_mul' le_rfl hMaxBound_6
  have analyticAtId : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) * S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam k c) -
      equivPerm_8 D S.δ0 ![equivPermLam k c 0, equivPermLam k c 2, equivPermLam k c 1, equivPermLam k c 3]) ≤ S.finsuppStrictBound 2 * X := by
    refine xLeY_23 _ _ ((equivPermLeMax_9 hR D S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hsbImpl depGt_2 getDInProof_2).trans ?_)
    rw [mul_pow (S.finsuppStrictBound 2) X]; exact mul_le_mul' le_rfl hMaxBound_6
  exact maxIdentity_246 S d (equivPermLam k c) hsbImpl.eq (S.finsuppStrictBound 2 * X) (fun h => Or.inl (isAdicCompleteIdeal_2 h))
    (fun h => Or.inl (cBImpl h)) (fun h _ => Or.inl (cB' h)) (fun _ _ => tFImpl) (fun _ _ _ => analyticAtId)
    (fun h => absurd (hDetFinThree_19 0) h.ne)

theorem powLeX_3 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem powNeZero_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : SubMatrixRelEqCases D c) (k : Fin 4) :
    (equivPermLam k c 0 ^ 8 + equivPermLam k c 3 ^ 8 = equivPermLam k c 1 ^ 8 + equivPermLam k c 2 ^ 8) ∧
      ∀ j, equivPermLam k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat, n]

theorem maxIdentity_275 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : SubMatrixRelEqCases D c) (X : Γ) (hX : max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) := by
  obtain ⟨heq, hNeInProof⟩ := powNeZero_34 hs k
  set c' := equivPermLam k c with hc'
  have hM := powLeX_3 hX
  obtain ⟨hnA, hep, hjm⟩ := (equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c).1 k
  obtain ⟨-, hSep_11, sep, hSep_9, hSep_10⟩ := equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.finsuppStrictBound 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hByIdentity_183 : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    have e8 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [e8, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) with hMdefImpl
  have hbound : ∀ y : Γ, y ≤ S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound c') (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c') ^ 2 →
      y ≤ S.finsuppStrictBound 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c' * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c') (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c') ≤
      S.finsuppStrictBound 2 * X := by
    rw [hep, hjm]
    have a1 : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ≤ M :=
      (mul_le_of_le_one_left' (hByIdentity_183.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ S.finsuppStrictBound 2 * M :=
      max_le ((mul_le_mul_left hByIdentity_183 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c)
        ≤ M * (S.finsuppStrictBound 2 * M) := mul_le_mul' a1 a2
      _ = S.finsuppStrictBound 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul_right hM _
  obtain ⟨isAdicCompleteIdeal_2, cBImpl, cB'⟩ := equivPermBound_4 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine maxIdentity_246 S d c' heq _ (fun h => Or.inl (isAdicCompleteIdeal_2 h)) (fun h => Or.inl (cBImpl h))
    (fun h _ => Or.inl (cB' h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (equivPermLeMax_12 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity c' heq hNeInProof h0 h2)
  · intro h0 h1 _
    have := equivPermLeMax_12 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [hNeInProof])
      (by simpa [hSep_11] using h0) (by simpa [hSep_11] using h1)
    rw [hSep_11, sep, hSep_9, hSep_10] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (equivPermLeMax_5 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity c' heq hNeInProof h0 h1 h2)

theorem xEqOne_10 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem xLeY_28 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem xLtY_13 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem derivationLeibnizEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hvImpl : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hvImpl i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (hvImpl j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := hplImpl i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold maxWronskianRatio
  rw [hn, hs]

theorem mapOneMapOneEqZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have primrecGtUnpair : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 3, 2, 1] (by decide) primrecGtUnpair d2
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![2, 1, 0, 3] (by decide) primrecGtUnpair d2
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])

theorem powBoundInProof_1356 (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have matrixInProof_26 : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have continuousLinearMapInProof : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, continuousLinearMapInProof, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 2) h2)
      _ = t * X := by rw [one_mul]
  · have e7Impl : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl e7Impl) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := continuousLinearMapInProof

theorem maxBound_87 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hX : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hq : (ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ∨
      ¬ ∃ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) :
    S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2 ≤
      S.finsuppStrictBound 2 * X ∧
    S.finsuppStrictBound 16 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) *
        scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 ≤ S.finsuppStrictBound 2 * X ∧
    S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 4 ≤
      (S.finsuppStrictBound 2 * X) ^ 2 ∧
    S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 7 * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
          (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 3 ≤
      (S.finsuppStrictBound 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.finsuppStrictBound (algebraMap K F z) = 1 :=
    xEqOne_10 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := mapOneMapOneEqZeroEq D S.finsuppStrictBound a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.finsuppStrictBound 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hMDivisibility : S.finsuppStrictBound 64 = S.finsuppStrictBound 2 ^ 6 := by rw [← map_pow]; norm_num
  have expInProof_148 : S.finsuppStrictBound 16 = S.finsuppStrictBound 2 ^ 4 := by rw [← map_pow]; norm_num
  have hEqInProof_54 : S.finsuppStrictBound 256 = S.finsuppStrictBound 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := subMemSubmodule a (algebraMap K F z) q with hBEqMatrix
  have hpe : firstWronskianRatio D S.finsuppStrictBound b ≤ maxWronskianRatio D S.finsuppStrictBound b := by
    unfold firstWronskianRatio maxWronskianRatio
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.finsuppStrictBound 2 * max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ X ∧
      S.finsuppStrictBound 2 * (max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold ToMultisetCondition at hr
      rw [ite_eq_left he] at hr
      have hE : max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) = firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b :=
        max_eq_right hr.1.le
      unfold DisjointSubgroupEquivCondition at hnd
      have hlt : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 < X :=
        xLtY_13 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have hNeInProof : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold xi2 at hX
      rw [dite_eq_right hno, dite_eq_left hNeInProof] at hX
      have hc : hNeInProof.choose = q := qIdentity_28 S.finsuppStrictBound a _ hζ hs _ _ hNeInProof.choose_spec he
      rw [hc] at hX
      change max (firstWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := xLeY_28 hX
      rw [← hep] at hM
      have hnr : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 b := fun h => hno ⟨q, h⟩
      unfold ToMultisetCondition at hnr
      rw [ite_eq_left he] at hnr
      have hsq : max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ X := by
        rcases le_or_gt (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (firstWronskianRatio D S.finsuppStrictBound b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b)) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [hMDivisibility, expInProof_148, hEqInProof_54]
  exact powBoundInProof_1356 _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end MaxMaxMaxCommPosbTheory


theorem maxIdentity_188 (hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) ∧
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') →
      ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ hs
  have hx0 : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero ((S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X))) →
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) c) (S.finsuppStrictBound 2 * X)) =
        logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 c) (S.finsuppStrictBound 2 * X)) :=
    fun c h => maxIdentity_220 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have hAlgebraMapStrictBound_5 : ∀ q' : Fin 3 × Bool, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 →
      ((ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') ∧
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') ∧
        ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q'')) →
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q')) (S.finsuppStrictBound 2 * X)) =
        logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) (S.finsuppStrictBound 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := MaxMaxMaxCommPosbTheory.maxBound_87 S a z X hz hs hB.2.2.1 q' he hc
    have hscImpl := (hC0Impl q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact MaxMaxMaxCommPosbTheory.maxIdentity_258 S d _ hscImpl he _ l1 l2Impl k hk
    · exact MaxMaxMaxCommPosbTheory.maxIdentity_278 S d _ hscImpl he _ l1 expLeNorm logLeMul k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨hq0Impl, hValuationEqNotLt⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), univSup_4 D w δ (subMemSubmodule a (algebraMap K F z) (i, t)) =
        univSup_4 D w δ (subMemSubmodule a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [univSupIdentity_11 D w δ a _ i t, univSupIdentity_11 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((hC0Impl (i, s)).2 hr).1
    have hToListEqSublist := hnd (i, s) hr
    by_cases he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1
    · exact hAlgebraMapStrictBound_5 (i, s) he (Or.inl ⟨hr, hxz, hToListEqSublist⟩)
    · have hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => MaxMaxMaxCommPosbTheory.maxIdentity_80 hR S d _ (hC0Impl (i, s)).1 hr he hToListEqSublist X hz2 k
  · exact hAlgebraMapStrictBound_5 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hq0Impl
    rw [aIdentity_140]
    have hx : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
      unfold xi2
      rw [dite_eq_right hno, dite_eq_right (fun ⟨q', h⟩ => hValuationEqNotLt q' h)]
    have hMulLeMulLeftIdentity : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => MaxMaxMaxCommPosbTheory.maxIdentity_275 hR S d a hs X hMulLeMulLeftIdentity k

theorem univIdentity_91 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def equivPerm_48 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem equivPermIdentity_32 {F : Type} (b : Fin 4 → F) :
    existsFrameFlat b = fun i => b (equivPerm_48 i) := by
  funext i; fin_cases i <;> rfl

theorem bIdentity_40 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl

theorem univIdentityEquivPermEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  rw [equivPermIdentity_32]
  exact univIdentity_91 equivPerm_48 (fun i => w (b i))

theorem unfoldUnivIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [univIdentityEquivPermEq_2, equivPermIdentity_32]
  congr 1
  exact univIdentity_91 (Equiv.prodCongr equivPerm_48 equivPerm_48)
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
end submoduleInProof_397
end Arithmetic.FourTermEighthPowers
end
end
