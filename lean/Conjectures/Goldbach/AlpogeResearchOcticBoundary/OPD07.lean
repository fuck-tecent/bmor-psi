import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD06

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
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem algebraMapLeX_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s))) ≤ X := by
  unfold ToMultisetCondition at hr
  rw [ite_eq_right hc] at hr
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    unfold maxNonnegative_3
    rw [ite_eq_left hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem powBoundInProof_1928 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (tendstoGtRel_3 : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := leSupMemUnivEq_2 (S.w d) a heq hon
  have hL : ∀ u v, S.w d (coordinateWronskian D a u v / (a u * a v)) = S.w d (coordinateWronskian D a u v) * (maxCoordinateValuation (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have hLe : ∀ u v, S.w d (coordinateWronskian D a u v / (a u * a v)) ≤ maxWronskianRatio D (S.w d) a := fun u v => by
    rw [hL, maxWronskianRatio, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set notBallCountable := pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) with hnc
  have hknImpl : S.w d (coordinateWronskian D a k l / (a k * a l)) ≤ notBallCountable := by
    rw [hL, hnc, nonnegativeEqMax_7 D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    rw [← (algebraMapIdentity_603 D (S.w d) a z hz (1, s)).2]
    unfold maxNonnegative_3
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := powIdentity_523 (S.w d) e _ _ _ _ _ _ _ _ _
    (powEqMul_120 S a e he i j hIDistinct_2 hi hj d)
    (powEqMul_120 S a e he k l hKDistinct hk hl d)
    (powEqMul_120 S a e he m n hMDistinct_3 hm hn d)
    (powIdentity_687 S a heq hN h1.1 i j hij d)
    (powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d)
    (powIdentity_791 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact tendstoGtRel_3 hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ S.w d (coordinateWronskian D a k l / (a k * a l)) := by
        rw [← powEqMul_120 S a e he i j hIDistinct_2 hi hj d,
          ← powEqMul_120 S a e he k l hKDistinct hk hl d, map_mul, map_mul,
          powIdentity_687 S a heq hN h1.1 i j hij d,
          powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
            S.w d (coordinateWronskian D a m n / (a m * a n))
          ≤ maxWronskianRatio D (S.w d) a * notBallCountable * notBallCountable * maxWronskianRatio D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hLe i j) (hA.trans hknImpl)) hknImpl) (hLe m n)
        _ = (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ maxWronskianRatio D (S.w d) a * (notBallCountable * notBallCountable) * maxWronskianRatio D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (hLe i j) (mul_le_mul' hknImpl hknImpl)) (hLe m n)
      _ = (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem powBoundInProof_1047 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have prodEqMul := hA.mul (h ^ 2) (h ^ 2)
  have maxLeMaxRightMap := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at maxLeMaxRightMap
  rw [a2] at prodEqMul
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 prodEqMul maxLeMaxRightMap
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine maxLeMaxRightMap.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) prodEqMul
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem mkSingleIdentity {F : Type} [Field F]
    (hEvalIdentity_12 powIdentity_1224 basisDerivation_2 mkSingle derivationRestrictScalars_2 basisDerivationMkSingle_3 basisDerivationMkSingle_2 derivationInProof_136 basisDerivationMkSingle h B E e1 e2 ρ : F) (hh : h ≠ 0) (_hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : basisDerivationMkSingle_2 = h ^ 8 * derivationRestrictScalars_2 + E * basisDerivationMkSingle_3 + e1) (r2 : basisDerivationMkSingle_3 = 8 * h ^ 7 * powIdentity_1224 + e2)
    (addBound : derivationRestrictScalars_2 = 2 * (4 * B ^ 7 * hEvalIdentity_12 + (B ^ 4 - 1) + ρ)) (zMod_4 : derivationInProof_136 = 8 * B ^ 7 * basisDerivation_2)
    (hboundaryEq : basisDerivationMkSingle = h ^ 8 * derivationInProof_136 + E * (8 * h ^ 7 * mkSingle)) :
    h ^ 4 * E * (mkSingle / h) * ((basisDerivationMkSingle_2 * mkSingle - powIdentity_1224 * basisDerivationMkSingle) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (mkSingle / h) * (B ^ 8 * (4 * ((hEvalIdentity_12 * mkSingle - powIdentity_1224 * basisDerivation_2) / (B * h))) +
        ((B ^ 4 - 1) * (mkSingle / h) + ρ * (mkSingle / h) + (E * e2 + e1) * (mkSingle / h) / (2 * h ^ 8))) := by
  subst r1 r2 addBound zMod_4 hboundaryEq
  field_simp
  ring

theorem lamIdentity_142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1)
    (ofMulPow_2 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (coeffInProof_53 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (hPowEqOne_4 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (k1Impl : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (k2Impl : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (k3 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (equivPermLam_2 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : eighthPowerDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold eighthPowerDifference
    rw [mul_pow, hPowEqOne_4, one_mul]
    field_simp
  have hcoefImpl : eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold eighthPowerDifference
    rw [mul_pow, hPowEqOne_4, one_mul]
    field_simp
  have derivationInProof_133 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using coeffInProof_53)]
  have listHeightLog : b 1 / b 3 ≠ 0 := div_ne_zero hb1 coeffInProof_53
  have residueEqZero_2 : equivPermLam_2 D δ b = eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) := by
    unfold equivPermLam_2; ring
  rw [residueEqZero_2, hcoefImpl, hbe, hL]
  rw [hL] at k1Impl k2Impl k3
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with hBallIdentity_2
  set L := D h / h with hLdef
  set J := 4 * symbol D δ B h with hJdef
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have he2Impl := powBoundInProof_1047 w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have hidImpl := mkSingleIdentity (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) listHeightLog hB0 hE ofMulPow_2
    (by ring) (by ring) (by field_simp; ring)
    (by rw [hBallIdentity_2, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have hmainImpl : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [hLdef, hJdef]; unfold symbol
    rw [← hidImpl]; ring
  rw [hmainImpl]
  have hw2Impl : w 2 ≠ 0 := by simpa using ofMulPow_2
  have hJ0Impl : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le k2Impl)
  have sumFinsuppEquivProdFinsuppInProof_3 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have hB2 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ k2Impl
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) hB2) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ k2Impl
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact k3
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have t3Impl : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, derivationInProof_133, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact k3)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl he2Impl
          _ = w 2 * w E := by rw [derivationInProof_133, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, derivationInProof_133, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw2Impl, one_mul, one_mul] at this
  have hrestImpl : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [sumFinsuppEquivProdFinsuppInProof_3]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt k1Impl t2)) t3Impl)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, sumFinsuppEquivProdFinsuppInProof_3, map_pow, derivationInProof_133, one_pow,
    one_mul]

theorem mulBoundInProof_503 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (c : F) (hc4Impl : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hc4Impl, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have prodEqMul := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 prodEqMul m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, hc4Impl] at prodEqMul
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc4Impl
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine prodEqMul.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem powIdentity_1120 {F : Type} [Field F]
    (x y t c hMonomialIdentityIdentity hSubmoduleZModIdentity_7 hLeAddRightIdentity_2 hAlgebraMapIdentity_37 derivationDerivation_2 powIdentity_1224 detFinThree_33 detFinThree_32 detFinThree_36 φ rangeNatDegree_2 algebraMapIdentity_8 Dt Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((detFinThree_32 * ((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) - detFinThree_36 * (c * ((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (Dt * hSubmoduleZModIdentity_7 - hLeAddRightIdentity_2 * algebraMapIdentity_8) - rangeNatDegree_2 * (t * hSubmoduleZModIdentity_7 - hLeAddRightIdentity_2 * y) + hMonomialIdentityIdentity * (t * algebraMapIdentity_8 - Dt * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((detFinThree_32 - detFinThree_33 - φ * (c * ((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2))) / (c * (x / y))) *
        (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) -
      4 * ((detFinThree_36 - powIdentity_1224 - φ * ((t * algebraMapIdentity_8 - y * Dt) / t ^ 2)) / (y / t)) *
        (((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2) / (x / y)) +
      4 * ((detFinThree_33 - c * derivationDerivation_2 - x / y * hAlgebraMapIdentity_37) / (c * (x / y))) * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) +
      4 * hAlgebraMapIdentity_37 / c * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) -
      4 * ((hMonomialIdentityIdentity - x / y * hSubmoduleZModIdentity_7 - y * derivationDerivation_2) / x) * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) +
      4 * ((hSubmoduleZModIdentity_7 - y / t * hLeAddRightIdentity_2 - t * powIdentity_1224) / y) * (((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem denLeMul {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem symbolStrictBound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hc4Impl : c ^ 4 = 1) (hDrestrict : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (l2Impl : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hc4Impl
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hc4Impl, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have isHomogeneousTotalDegree_4 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hMulEqPow_6 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, hDrestrict, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have detIsHomogeneous : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have hMulEqMulLtOfLtOneLeft : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [hMulEqPow_6] at hφ1
  have hφ2 := hφ (y / t)
  rw [isHomogeneousTotalDegree_4] at hφ2
  have maxLeMaxRightMap := hA.mul c (x / y)
  have modelInProof := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at modelInProof
  have sizeInProof := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at sizeInProof
  simp only [Nat.cast_ofNat] at maxLeMaxRightMap modelInProof sizeInProof
  unfold symbol
  rw [isHomogeneousTotalDegree_4, hMulEqPow_6, powIdentity_1120 x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, detIsHomogeneous, dA]
  have hMulNeMulNeZero_9 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using hMulNeMulNeZero_9
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := denLeMul w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 l2Impl
  have t2 := denLeMul w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have t3Impl := denLeMul w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (maxLeMaxRightMap.trans (le_of_eq (by rw [map_mul]))) l2Impl
  have ltOfLeOfNeSubAddCancel := denLeMul w _ _ (D y / y - D t / t) Λ h2' hx
    (modelInProof.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) l2Impl
  have powBoundInProof_10 := denLeMul w _ _ (D x / x - D y / y) Λ h2' hy
    (sizeInProof.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have univPiFinset : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (mulBoundInProof_503 w δ hA h2' c hc4Impl) l2Impl
  have L := fun {u v : F} (hu : w u < Λ) (hvImpl : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hvImpl),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hvImpl)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt hMulEqMulLtOfLtOneLeft)).1 (t2.trans_lt hMulEqMulLtOfLtOneLeft)).2 (t3Impl.trans_lt hMulEqMulLtOfLtOneLeft)).1
    (univPiFinset.trans_lt hMulEqMulLtOfLtOneLeft)).1 (ltOfLeOfNeSubAddCancel.trans_lt hMulEqMulLtOfLtOneLeft)).2 (powBoundInProof_10.trans_lt hMulEqMulLtOfLtOneLeft)).1

theorem powEqAlgebraMap_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have hAlgebraMapIdentity_32 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, hAlgebraMapIdentity_32, map_neg, map_one]
  by_contra hno
  push Not at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, hAlgebraMapIdentity_32]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, hAlgebraMapIdentity_32]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem lamIdentity_146 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (hb0Impl : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (coeffInProof_53 : b 3 ≠ 0) (Q : F) (hQ : S.finsuppStrictBound Q = maxWronskianRatio D S.finsuppStrictBound a) (hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0)
    (hn : S.finsuppStrictBound (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (b 0 * b 1 * b 3))
    (l1 : S.finsuppStrictBound (D (b 0) / b 0 - D (b 1) / b 1) ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (l2Impl : S.finsuppStrictBound (D (b 1) / b 1 - D (b 3) / b 3) ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hL0Impl : S.finsuppStrictBound (lam D b) ≤ maxWronskianRatio D S.finsuppStrictBound a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (frameInProof_4 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (hk1Impl : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (equivPermLam_2 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, hLe_107, hB⟩ := powEqAlgebraMap_19 (S.w d) z hz (b 0 / b 1) frameInProof_4
  set c := algebraMap K F κ with hCEqAdd
  have hc4Impl : c ^ 4 = 1 := by rw [hCEqAdd, ← map_pow, hLe_107, map_one]
  have hPowEqOne_4 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hc4Impl, one_pow]
  have hDrestrict : D c = 0 := Derivation.map_algebraMap D κ
  have subgroupEquivIdentity := S.subgroupEquivIdentity
  have hJ0Impl := symbolStrictBound D S.finsuppStrictBound S.δ0 (S.δ d) subgroupEquivIdentity φ hφ hs0 (b 0) (b 1) (b 3) c Q
    hb0Impl hb1 coeffInProof_53 hc4Impl hDrestrict (maxWronskianRatio D S.finsuppStrictBound a) hep l1 l2Impl hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with hJdef
  have hJcImpl : S.finsuppStrictBound J = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact hJ0Impl)
  have hJdImpl : S.w d J = S.w d Q := subEqZeroMapZeroEq_2 S (by rw [hQ]; exact hJ0Impl) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have frameInProof_8 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, hc4Impl, one_mul]
  have k1Impl : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [frameInProof_8, map_mul, hJdImpl]; exact hk1Impl
  have k2Impl : S.w d (2 * lam D b) < S.w d J := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hJcImpl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (lam D b) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a := mul_le_mul' le_rfl hL0Impl
      _ < maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have k3 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ k1Impl
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have idealInProof_67 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl idealInProof_67) le_rfl
      _ = _ := by rw [mul_one]
  have hEImpl : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, hPowEqOne_4, one_mul]; exact hE
  have hrel := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) (oneStrictBound_41 S d) (S.ap d)).2
  rw [lamIdentity_142 D (S.w d) (S.δ d) (S.ap d) (oneStrictBound_41 S d) ofMulPow_2 hrel b
    hb1 coeffInProof_53 hw c hPowEqOne_4 hB hEImpl k1Impl k2Impl k3, hJdImpl]

theorem addIdentity_867 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor equivPermLam
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove]; ring

theorem addIdentity_1003 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor equivPermLam
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove]; ring

theorem powLtMul_2 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have extInProof_11 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero extInProof_11))
      _ = 1 := mul_inv_cancel₀ extInProof_11
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem mulStrictBound_28 {F : Type} [Field F] (w : Valuation F Γ) (N maxWronskianRatio : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = maxWronskianRatio) (hep : maxWronskianRatio ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (algebraMapInProof_155 : w (n * R - P * (t * m)) < maxWronskianRatio * N ^ 7) (hm : w (m / (x * y) - e * u) < maxWronskianRatio)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < maxWronskianRatio * w (x * y * t) := by
  have hR0Impl : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have hMulNeMulNeZero_9 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have hPowEqZeroLtIff_3 : 0 < maxWronskianRatio * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have b2Impl : w (P * t * (x * y) * (m / (x * y) - e * u)) < maxWronskianRatio * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * maxWronskianRatio := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = maxWronskianRatio * N ^ 7 := mul_comm _ _
  have b3Impl : w (P * (x * y * t) * e * (2 * s)) < maxWronskianRatio * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, hMulNeMulNeZero_9, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (maxWronskianRatio * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < maxWronskianRatio * N ^ 7 := mul_lt_of_lt_one_left hPowEqZeroLtIff_3 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < maxWronskianRatio * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt algebraMapInProof_155 b2Impl)) b3Impl)
  rw [key, map_div₀, hR, hMulNeMulNeZero_9, div_eq_mul_inv]
  have extInProof_11 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < maxWronskianRatio * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero extInProof_11))
    _ = maxWronskianRatio * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ extInProof_11, mul_one]

theorem powStrictBound_144 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with hxdef
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hLamIdentity_2 : w x ≤ N ^ 4 := by
    have h4Impl : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h4Impl 1) (h4Impl 3))
      (Valuation.map_sub_le _ (h4Impl 0) (h4Impl 2))
  refine lt_of_le_of_ne hLamIdentity_2 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [hxdef]; linear_combination heq
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have finsuppSingle_53 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left hNDistinct h2
  have hbig : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hbig]; exact finsuppSingle_53), hbig]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left hNDistinct h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem powLeX_4 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (algebraMapInProof_155 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
    S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    change S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := leSupMemUnivEq_2 (S.w d) a hs.eq hon
  have hallImpl := existsMemEqSupUnivEq_8 S a d htd
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hSmallIdentity_3 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i => le_of_eq (hallImpl i)
  have algebraMapLePow_2 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have := algebraMapLePow_2 0 1
    rw [h0, zero_mul] at this
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.finsuppStrictBound (a 0) * S.finsuppStrictBound (a 0) = maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by rw [hallImpl 0, sq]
  have pdiv : ∀ i j k l, S.finsuppStrictBound (coordinateWronskian D a i j / (a k * a l)) ≤ maxWronskianRatio D S.finsuppStrictBound a := fun i j k l => by
    rw [map_div₀, map_mul, hallImpl k, hallImpl l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact algebraMapLePow_2 i j
  have dl : ∀ i j, S.finsuppStrictBound (D (a i) / a i - D (a j) / a j) ≤ maxWronskianRatio D S.finsuppStrictBound a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = coordinateWronskian D a j i / (a j * a i) := by
      unfold coordinateWronskian; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have hDetFinThree_43 := powStrictBound_144 S.finsuppStrictBound a (maxCoordinateValuation S.finsuppStrictBound a) hN hSmallIdentity_3 hle hs.eq h1.2.1
  have matroidInProof_9 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    subEqZeroMapZeroEq_2 S (by rw [h1.2.1]; exact hDetFinThree_43) d
  have hPowIdentity_664 : S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact hDetFinThree_43)
  have hPowIdentity_361 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have hlam : S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← powEqMul_120 S a e he 2 3 (by decide) (hallImpl 2) (hallImpl 3) d, map_mul,
      powIdentity_687 S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have hR0Impl : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have hAevalEqSubEqZero : S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have hValGt : ∀ u v : F, S.finsuppStrictBound u = maxCoordinateValuation S.finsuppStrictBound a ^ 4 → S.finsuppStrictBound v = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (u * e * v) = maxWronskianRatio D S.finsuppStrictBound a := fun u v hu hvImpl => by
    rw [map_mul, map_mul, hu, hvImpl, ← he.1, mul_comm (maxCoordinateValuation S.finsuppStrictBound a ^ 4), mul_assoc, ← pow_add]
  have hE := algebraMapLeX_2 S a z X d s hr hc hZImpl
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, hPowIdentity_361, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : subMemSubmodule a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have E1Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * coordinateWronskian D a 0 2)) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := (algebraMapInProof_155 1).2
    rw [addIdentity_867] at E1Impl
    have hn := mulStrictBound_28 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (coordinateWronskian D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN hSmallIdentity_3 hPowIdentity_664
      hAevalEqSubEqZero he.1 hep (hallImpl 0) (hallImpl 2) (hallImpl 3) (hs.ne 0) (hs.ne 2) E1Impl
      (he.2 0 2 (by decide) (hallImpl 0) (hallImpl 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 2 2)
        (powBoundInProof_1145 S a 3 3)) (powBoundInProof_1145 S a 1 3))
    have hLogEqBy_24 : lam D ![a 0, a 2, a 1, a 3] = -(coordinateWronskian D a 2 3 / (a 2 * a 3)) := by
      unfold lam coordinateWronskian; simp; ring
    have frameInProof_4 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordinateValuation (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have locInProof_62 := lamIdentity_146 arithmeticAllDegreesForm D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (hValGt _ _ hAevalEqSubEqZero hPowIdentity_664) hep hn
      (dl 0 2) (dl 2 3) (by rw [hLogEqBy_24, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [frameInProof_4, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [frameInProof_4, hLogEqBy_24, Valuation.map_neg, hlam, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), matroidInProof_9]
        exact powLtMul_2 _ _ _ _ hR0Impl hed hP0 hNdImpl hon.1)
    rw [locInProof_62, hLogEqBy_24, Valuation.map_neg, hlam, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), matroidInProof_9] at hE
    exact hE
  | true =>
    have hch : subMemSubmodule a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have subalgebraInProof_4 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * coordinateWronskian D a 1 3)) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := (algebraMapInProof_155 0).2
    rw [addIdentity_1003] at subalgebraInProof_4
    have hn := mulStrictBound_28 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (coordinateWronskian D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN hSmallIdentity_3 h1.2.1
      h1.1 he.1 hep (hallImpl 1) (hallImpl 3) (hallImpl 2) (hs.ne 1) (hs.ne 3) subalgebraInProof_4
      (he.2 1 3 (by decide) (hallImpl 1) (hallImpl 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 1)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 2))
    have hLogEqBy_24 : lam D ![a 1, a 3, a 0, a 2] = coordinateWronskian D a 2 3 / (a 2 * a 3) := by
      unfold lam coordinateWronskian; simp; ring
    have frameInProof_4 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordinateValuation (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, matroidInProof_9]
    have locInProof_62 := lamIdentity_146 arithmeticAllDegreesForm D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (hValGt _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [hLogEqBy_24]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [frameInProof_4, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [frameInProof_4, hLogEqBy_24, hlam, map_mul, map_mul]
        exact powLtMul_2 _ _ _ _ hR0Impl hed hP0 hNdImpl hon.1)
    rw [locInProof_62, hLogEqBy_24, hlam, map_mul, map_mul] at hE
    exact hE


theorem powBoundInProof_1810 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (_hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    change S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact powBoundInProof_1928 S a z X hz hs.eq hN pairInProof_27 h1 e he d s hZImpl hon
    (fun hPR => powLeX_4 arithmeticAllDegreesForm D S a z X hz hs h1 e he
      (powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl
        (existsMemEqSupUnivEq_8 S a d (leSupMemUnivEq_2 (S.w d) a hs.eq hon)))
      d s hr hc hZImpl hon hPR)

theorem leSupMemUnivEq_8 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ maxCoordinateValuation w a → w (a i ^ n) < maxCoordinateValuation w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) ≠ maxCoordinateValuation w a →
      w (a i ^ 4 - a j ^ 4) = maxCoordinateValuation w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) ≠ maxCoordinateValuation w a →
      w (a j ^ 4 - a i ^ 4) = maxCoordinateValuation w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨h01Impl, hAddSubgroupBound, h12⟩ := hon
  have c0 : w (a 0) = maxCoordinateValuation w a → w (a 1) = maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at h01Impl; exact lt_irrefl _ h01Impl,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at hAddSubgroupBound; exact lt_irrefl _ hAddSubgroupBound⟩
  have c1 : w (a 1) = maxCoordinateValuation w a → w (a 0) = maxCoordinateValuation w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at h01Impl; exact lt_irrefl _ h01Impl
  have c2 : w (a 2) = maxCoordinateValuation w a → w (a 0) = maxCoordinateValuation w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at hAddSubgroupBound; exact lt_irrefl _ hAddSubgroupBound
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = maxCoordinateValuation w a := hk.symm
  have hN : maxCoordinateValuation w a ≠ 0 := by
    intro h0
    have h4 := h01Impl
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = maxCoordinateValuation w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = maxCoordinateValuation w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < maxCoordinateValuation w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have finsuppSingle_53 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show maxCoordinateValuation w a ^ 8 = maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hS
          _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 := mul_lt_mul_of_pos_right h01Impl hpos
      have h8Impl := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ finsuppSingle_53, map_pow, h2] at h8Impl
      exact lt_irrefl _ h8Impl
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ maxCoordinateValuation w a := fun h => h0 (c1 h)
    have n2Impl : w (a 2) ≠ maxCoordinateValuation w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = maxCoordinateValuation w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' n2Impl
      · exact hk'
    have hPowEqBy_34 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = maxCoordinateValuation w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ hPowEqBy_34, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordinateValuation w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) n2Impl)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem powBoundInProof_1206 (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem nonnegativeEqMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    pairedWronskianRatio D w (subMemSubmodule a (algebraMap K F z) (2, s)) =
      max (w (coordinateWronskian D a 0 3)) (w (coordinateWronskian D a 1 2)) / maxCoordinateValuation w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    oneIdentity_272 w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (coordinateWronskian D a 2 1) = w (coordinateWronskian D a 1 2) := by
    rw [show coordinateWronskian D a 2 1 = -coordinateWronskian D a 1 2 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  unfold pairedWronskianRatio
  rw [(algebraMapIdentity_603 D w a z hz (2, s)).1]
  cases s
  · have e1 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * coordinateWronskian D a 0 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz]; ring
    have e2 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * coordinateWronskian D a 2 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * coordinateWronskian D a 2 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, Derivation.leibniz]; ring
    have e2 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * coordinateWronskian D a 0 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem powBoundInProof_1135 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h' : S.finsuppStrictBound (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := leSupMemUnivEq_8 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a →
      S.w d (coordinateWronskian D a x y) / maxCoordinateValuation (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, powEqMul_120 S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have univIdentityBound : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [nonnegativeEqMax_6 D (S.w d) a z hz s,
      ← powIdentity_791 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n hMDistinct_3 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hDetFinThree_9 : ∀ x y, x ≠ y → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(algebraMapIdentity_603 D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [← powIdentity_687 S a hs.eq hN h1.1 i j hij d]; exact hDetFinThree_9 i j hIDistinct_2 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [← powIdentity_1201 S a hs.eq hN h1.2.1 k l existsDenCast d]; exact hDetFinThree_9 k l hKDistinct hk hl
  have hZImpl := (algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (2, s) hr).1
  have hNeInProof : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hZImpl)
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := powBoundInProof_1206 _ _ _ _ _ _ X hq univIdentityBound hP hR hNeInProof
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem powBoundInProof_1326 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem powBoundInProof_957 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact powBoundInProof_1135 pderivInProof_11 D S a z X hz hs ht pairInProof_27 h1 e he d s hr hon hq
  · exact powBoundInProof_1326 (S.w d) a e X hq (hH hq)

theorem algebraMapLeX (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) ≤ X := by
  have hZImpl := (algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold ToMultisetCondition at hR
  rw [ite_eq_right hc] at hR
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hZImpl)
  unfold maxNonnegative_3
  rw [ite_eq_left hnb]
  exact le_max_right _ _

theorem compatInProof_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.subgroupEquivIdentity
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.finsuppStrictBound g * S.finsuppStrictBound (S.δ d h - S.δ0 h - φ * D h) ≤ S.finsuppStrictBound g * (S.finsuppStrictBound 2 * S.finsuppStrictBound h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound g * S.finsuppStrictBound h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.finsuppStrictBound h * S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound h * (S.finsuppStrictBound 2 * S.finsuppStrictBound g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound g * S.finsuppStrictBound h) := by rw [mul_left_comm, mul_comm (S.finsuppStrictBound h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem symbolIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem subLtOne_43 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem mulLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hz1Impl : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    subLtOne_43 w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := subLtOne_43 w x h2 (le_of_eq hx1) hx2
  have hZBound_5 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have hz4Impl : w (ζ ^ 4 - 1) < 1 :=
    subLtOne_43 w (ζ ^ 4) h2 (by rw [map_pow, hz1Impl, one_pow])
      (by rw [← pow_mul]; exact hZBound_5)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    subLtOne_43 w (ζ ^ 2) h2 (by rw [map_pow, hz1Impl, one_pow])
      (by rw [← pow_mul]; exact hz4Impl)
  have hzzImpl : w (ζ - 1) < 1 := subLtOne_43 w ζ h2 (le_of_eq hz1Impl) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hzzImpl)
  rw [map_mul, hz1Impl, one_mul]
  exact hxx

theorem symbolIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (hCastSuccIdentity : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [hCastSuccIdentity, hL]
  field_simp
  ring

theorem symbolIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aevalMvPolynomial_21 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    equivPermLam_2 D δ (subMemSubmodule a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((coordinateWronskian D a 1 3 / (a 1 * a 3)) *
      ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have hValueNonneg_2 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hc : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hValueNonneg_2 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero hValueNonneg_2 h2) h1
  have hCastSuccIdentity : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
  have hs := symbolIdentity_11 D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (coordinateWronskian D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 hCastSuccIdentity hL
  rw [← hs, hc]
  simp only [equivPermLam_2, eighthPowerDifference, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have hplImpl : coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * coordinateWronskian D a 1 3 := by
    simp [coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  rw [hplImpl]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (coordinateWronskian D a 1 3 * S) * heq

theorem powBoundInProof_1837 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hz1Impl : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : maxCoordinateValuation w ![1, 0, 0, ζ] = 1 := by
    unfold maxCoordinateValuation
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [hz1Impl]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := arithmeticAllDegreesForm K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with hTdef
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [hTdef]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, hz1Impl, one_mul]
    exact hT
  · rw [map_mul, map_mul, hz1Impl, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' hOneBound_37 hd1Impl
      _ = w 2 := one_mul _

theorem subStrictBound_8 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have hv0Impl : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr hv0Impl) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem addIdentity_899 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedCoordinateMinor D a b 0 = b 1 * coordinateWronskian D a 2 3 - b 2 * coordinateWronskian D a 1 3 + b 3 * coordinateWronskian D a 1 2 := by
  unfold deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem symbolEqMul_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + deletedCoordinateMinor D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * coordinateWronskian D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * coordinateWronskian D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [addIdentity_899]
  unfold symbol
  simp only [Function.comp, coordinateWronskian]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem symbolLtT {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT0Impl : T ≠ 0)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2) :
    S.finsuppStrictBound (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => inlInr (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := compatInProof_2 S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * coordinateWronskian D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * coordinateWronskian D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := symbolEqMul_9 D (S.δ d) a h1 h2 h3
    rw [addIdentity_899] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold scaledDifferentialMinor
    rw [addIdentity_899, e1]
    simp only [Function.comp, coordinateWronskian]
    field_simp
    ring
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.finsuppStrictBound (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self inlInr]
  have hex : ∀ i, S.finsuppStrictBound (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.finsuppStrictBound 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.finsuppStrictBound u ≤ S.finsuppStrictBound 2 * N →
      S.finsuppStrictBound (u * coordinateWronskian D a i j) ≤ S.finsuppStrictBound 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (hplImpl i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hPowBound_4 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero inlInr inlInr) inlInr
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.finsuppStrictBound 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.finsuppStrictBound 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.finsuppStrictBound 2 * N * (T * N ^ 2) = S.finsuppStrictBound 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ hPowBound_4]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0Impl) hw2Impl

theorem symbolLtPow {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT : S.finsuppStrictBound e * N ^ 8 = T) (hT0Impl : T ≠ 0)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0) ≤ T * N ^ 3)
    (hnuImpl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) ≤
      S.finsuppStrictBound 2 * T ^ 2 * N ^ 6) :
    S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr hT0Impl
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hNeInProof : ∀ i, a i ≠ 0 := fun i h0 => inlInr (by rw [← hN i, h0, map_zero])
  have hs := symbolLtT S d a N T hN inlInr hT0Impl hplImpl
  have hsub : ∀ x y : F, ∀ g : Γ, S.finsuppStrictBound x < g → S.finsuppStrictBound y < g → S.finsuppStrictBound (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.finsuppStrictBound x ≤ T → S.finsuppStrictBound y < T → S.finsuppStrictBound (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.finsuppStrictBound x * S.finsuppStrictBound y ≤ T * S.finsuppStrictBound y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have hMLeR_2 : ∀ x y : F, S.finsuppStrictBound x < T → S.finsuppStrictBound y ≤ T → S.finsuppStrictBound (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.finsuppStrictBound (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.finsuppStrictBound (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have hMulEqBy_185 : S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (coordinateWronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have hPowBound_4 : S.finsuppStrictBound (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have hM0Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, hPowBound_4]
    exact (div_le_iff₀ (pow_pos hNLeP 3)).mpr hm
  have hn : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) ≤ S.finsuppStrictBound 2 * T ^ 2 := by
    have e1 : (scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
        (scaledDifferentialMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := hNeInProof 1; have := hNeInProof 2; have := hNeInProof 3
      field_simp
    rw [e1, map_div₀, map_pow, hPowBound_4, ← pow_mul]
    exact (div_le_iff₀ (pow_pos hNLeP _)).mpr hnuImpl
  have h4 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have hLogIdentity_13 : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (hLogIdentity_13 0 2)
  have hc2Impl : S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (hLogIdentity_13 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.finsuppStrictBound ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.finsuppStrictBound 2 ≤ 1 := le_of_lt h2
  have hc : S.finsuppStrictBound ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have hPowEqPowAdd_2 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' hc2Impl (hsq 0 2)
    · rw [map_mul, map_mul, hPowEqPowAdd_2]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) hc2Impl
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := coordinateWronskian D a 1 3 / (a 1 * a 3) with hLdef
  set l23 := coordinateWronskian D a 2 3 / (a 2 * a 3) with detFinThree_42
  set M0 := scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) with detFinThree_38
  set subIsSymm := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with hCEqAdd
  have key : (L + subIsSymm) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (subIsSymm + M0) * (2 * (L - M0) + (subIsSymm + M0)) := by
    rw [hCEqAdd]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.finsuppStrictBound e ^ 2 * (S.finsuppStrictBound 2 * S.finsuppStrictBound c) ≤ S.finsuppStrictBound e ^ 2 * (S.finsuppStrictBound 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.finsuppStrictBound 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact hMLeR_2 _ _ h13 (Valuation.map_sub_le _ hL hMulEqBy_185)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound L * S.finsuppStrictBound M0 ≤ S.finsuppStrictBound 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) hM0Impl
      _ = S.finsuppStrictBound 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine hMLeR_2 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL hM0Impl)
      _ = T := one_mul _

theorem symbolEqMul_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (aevalMvPolynomial_21 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, aevalMvPolynomial_21, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = coordinateWronskian D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3
end NoncongruentCase
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
