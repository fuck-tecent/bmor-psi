import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.MaxSelfMultiplicative -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace mvPolynomialNeAeval_4


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem multiplicativeEqR (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [primrecSucc]

theorem multiplicativeIff_2 (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR]

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, primrecSuccIdentity_3]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem maxIdentity_3 (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
  rw [maxIdentity_3, maxIdentity_3]; simp [existsFrameFlat, max_comm]

theorem maxIdentity_226 (w : Valuation F Γ) (a : Fin 4 → F) :
    firstPairValuationRatio w (existsFrameFlat a) = max (w (a 2)) (w (a 3)) / maxCoordinateValuation w a := by
  rw [firstPairValuationRatio, unfoldLeAntisymmEq]; simp [existsFrameFlat]

omit [Field F] in
theorem aIdentity_28 (a : Fin 4 → F) : existsFrameFlat (existsFrameFlat a) = a := by
  funext i; fin_cases i <;> rfl

theorem oneBound_369 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem powIdentity_665 (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem oneBound_318 (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [powIdentity_665]; exact pow_le_one₀ zero_le (oneBound_369 w)

theorem valueNeZero_157 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  rw [maxIdentity_3]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

omit [Field F] in
theorem aIdentity_115 (a : Fin 4 → F) : resultantIffRoots false a = a := rfl
omit [Field F] in
theorem maxSelfEq_3 (a : Fin 4 → F) : resultantIffRoots true a = existsFrameFlat a := rfl

theorem maxSelfEq (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : maxCoordinateValuation w (resultantIffRoots s a) = maxCoordinateValuation w a := by
  cases s
  · rfl
  · exact unfoldLeAntisymmEq w a

theorem zeroLtIffMaxEq (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : ToMultisetCondition D w δ (resultantIffRoots s a)) : firstPairValuationRatio w (resultantIffRoots s a) = smallerPairValuationRatio w a := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hM : maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := maxIdentity_3 w a
  have hem : firstPairValuationRatio w a = max (w (a 0)) (w (a 1)) / maxCoordinateValuation w a := rfl
  have symbolInProof_4 := maxIdentity_226 w a
  have hscImpl : smallerPairValuationRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / maxCoordinateValuation w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have hplImpl : p ≤ maxCoordinateValuation w a := hM ▸ le_max_left _ _
  have algebraMapInProof_162 : q ≤ maxCoordinateValuation w a := hM ▸ le_max_right _ _
  cases s
  · rw [aIdentity_115] at hR ⊢
    rw [hem, hscImpl]; congr 1
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [symbolInProof_4, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm hplImpl h, h1, min_self]
  · rw [maxSelfEq_3] at hR ⊢
    rw [symbolInProof_4, hscImpl]; congr 1
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · rw [symbolInProof_4, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [symbolInProof_4, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [aIdentity_28, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm algebraMapInProof_162 h, h1, min_self]

theorem equivPermEqPow_17 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    eighthPowerDifference a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [eighthPowerDifference]; linear_combination heq

theorem maxSelfEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : eighthPowerGapRatio w (resultantIffRoots s a) = eighthPowerGapRatio w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, eighthPowerGapRatio, eighthPowerGapRatio, unfoldLeAntisymmEq, equivPermEqPow_17 a heq]; rfl

theorem valuationEqOne_52 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (eighthPowerDifference a) < m ^ 8 := by
    have h1 : eighthPowerGapRatio w a < (m / maxCoordinateValuation w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (oneBound_318 w))
    rw [eighthPowerGapRatio, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right hNDistinct).mp h1
  have key : ∀ x y : F, eighthPowerDifference a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra hNeInProof
    have hMaxEqPowLePowLeft : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow] at hb
      rw [max_eq_right h.le] at hMaxEqPowLePowLeft; exact absurd (lt_of_lt_of_le hb hMaxEqPowLePowLeft) (lt_irrefl _)
    · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow] at hb
      rw [max_eq_left h.le] at hMaxEqPowLePowLeft; exact absurd (lt_of_lt_of_le hb hMaxEqPowLePowLeft) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (equivPermEqPow_17 a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

omit [Field F] in
theorem finCasesEq_10 (a : Fin 4 → F) (k : Fin 4) : existsFrameFlat a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem univBound_22 (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : coordinateWronskian D (existsFrameFlat a) i j = coordinateWronskian D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [coordinateWronskian, finCasesEq_10]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem leAntisymmUnivBoundEq (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    maxWronskianRatio D w (resultantIffRoots s a) = maxWronskianRatio D w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, maxWronskianRatio, maxWronskianRatio, unfoldLeAntisymmEq]
    congr 1
    apply le_antisymm (univBound_22 w a)
    have := univBound_22 (D := D) w (existsFrameFlat a)
    rwa [aIdentity_28] at this

theorem nonnegativeIdentity_30 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s a) = pairedWronskianRatio D w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, pairedWronskianRatio, pairedWronskianRatio, unfoldLeAntisymmEq, max_comm]; rfl

theorem powBoundInProof_53 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  have hN : 0 < maxCoordinateValuation w a ^ 2 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 2
  rw [maxWronskianRatio, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem powEqEquivPerm_3 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    essFiniteTypeEqTrdeg D a ^ 2 =
      (coordinateWronskian D a 3 1 / y ^ 2) ^ 4 * (eighthPowerDifference a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : essFiniteTypeEqTrdeg D a = coordinateWronskian D a 3 1 ^ 2 * eighthPowerDifference a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [essFiniteTypeEqTrdeg, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem xBound_32 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hn : CondSuccCondition w a) (h2 : (2 : F) ≠ 0) : w (essFiniteTypeEqTrdeg D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := aevalElim_16.ne
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha aevalElim_16.eq hn
  have hem := zeroLtIffMaxEq w δ a ha s hR
  have hpos : weightedWronskianRatio D w (resultantIffRoots s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [weightedWronskianRatio, hem, maxSelfEq_2 w a aevalElim_16.eq, leAntisymmUnivBoundEq] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : maxCoordinateValuation w a = max (w (a 1)) (w (a 3)) := by rw [maxIdentity_3, h01Impl, h23, max_self, max_self]
  have hscImpl : smallerPairValuationRatio w a = min (w (a 1)) (w (a 3)) / maxCoordinateValuation w a := by
    rw [smallerPairValuationRatio, h01Impl, h23, max_self, max_self]
  have hep : w (coordinateWronskian D a 3 1) / maxCoordinateValuation w a ^ 2 ≤ maxWronskianRatio D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact powBoundInProof_53 w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have hPowIdentity_11 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have hScNeZero : 0 < smallerPairValuationRatio w a := by
    rw [hscImpl]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos hScNeZero 4) (mul_pos this (pow_pos hScNeZero 8))
  suffices h : w (essFiniteTypeEqTrdeg D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (essFiniteTypeEqTrdeg D a) ^ 2
      = (w (coordinateWronskian D a 3 1) / maxCoordinateValuation w a ^ 2) ^ 4 * eighthPowerGapRatio w a ^ 2 / (smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8)) := by
        rw [eighthPowerGapRatio, hscImpl, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            powEqEquivPerm_3 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            powEqEquivPerm_3 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 / (smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def tA (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * coordinateWronskian D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def tB (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * coordinateWronskian D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem totalDegreeIdentity (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h8Impl : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ h8Impl
  norm_num at h
  linear_combination h

theorem subIdentity_303 (a : Fin 4 → F) (aevalElim_16 : SubMatrixRelEqCases D a) (h8Impl : (8 : F) ≠ 0) : essFiniteTypeEqTrdeg D a = tB D a - tA D a := by
  have h1 := aevalElim_16.ne 1
  have h3 := aevalElim_16.ne 3
  have hd := totalDegreeIdentity (D := D) a aevalElim_16.eq h8Impl
  have aevalEqEvalEval : a 1 * a 2 ^ 7 * coordinateWronskian D a 3 2 - a 0 ^ 7 * a 3 * coordinateWronskian D a 1 0 = coordinateWronskian D a 3 1 * eighthPowerDifference a := by
    simp only [coordinateWronskian, eighthPowerDifference]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * aevalElim_16.eq
  have hkeyImpl : a 2 ^ 7 * coordinateWronskian D a 3 2 / a 3 - a 0 ^ 7 * coordinateWronskian D a 1 0 / a 1 = lam D a * eighthPowerDifference a := by
    rw [lam]; field_simp
    linear_combination aevalEqEvalEval
  simp only [essFiniteTypeEqTrdeg, tA, tB]
  rw [← sub_div, ← mul_sub, hkeyImpl]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuePos_217 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem logLeCard (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3))) :
    w (coordinateWronskian D a i j) * w g / (w 2 * maxCoordinateValuation w a ^ 4) ≤ X := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hN2 : 0 < maxCoordinateValuation w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (valuePos_217 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ pairedWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (coordinateWronskian D a i j) * w g ≤ (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) * (pairedWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
        mul_le_mul' (powBoundInProof_53 w a ha i j) hg'
    _ = (pairedWronskianRatio D w a * maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 4 := by
        rw [show maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * maxCoordinateValuation w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * maxCoordinateValuation w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem mulBoundInProof_427 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (h01Impl : w (a 0) = w (a 1)) (hnA : maxCoordinateValuation w a = w (a 3)) :
    w (tA D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : tA D a = coordinateWronskian D a 3 1 * coordinateWronskian D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [tA, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), h01Impl, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := logLeCard w a ha X h2 hnn 3 1 (coordinateWronskian D a 1 0) (by
    rw [show coordinateWronskian D a 1 0 = -coordinateWronskian D a 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem mulBoundInProof_273 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : maxCoordinateValuation w a = w (a 1)) :
    w (tB D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : tB D a = coordinateWronskian D a 3 1 * coordinateWronskian D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [tB, lam]; field_simp
  have hPowIdentity_11 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self hPowIdentity_11, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := logLeCard w a ha X h2 hnn 3 1 (coordinateWronskian D a 3 2) (by
    rw [show coordinateWronskian D a 3 2 = -coordinateWronskian D a 2 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem xBoundSubIdentityLe (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (aevalElim_16 : SubMatrixRelEqCases D a) (h2 : (2 : F) ≠ 0) (h8Impl : (8 : F) ≠ 0) (hz : MaxNonnegativeFullCondition D w δ a X) (hn : CondSuccCondition w a)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) :
    w (tA D a) ≤ X ∧ w (tB D a) ≤ X ∧ (w (a 1) < w (a 3) → w (tA D a) < X) ∧
      (w (a 3) < w (a 1) → w (tB D a) < X) := by
  have ha := aevalElim_16.ne
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha aevalElim_16.eq hn
  have hE := xBound_32 w δ a X aevalElim_16 hz hn h2
  have he := subIdentity_303 a aevalElim_16 h8Impl
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have hPowIdentity_11 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : maxCoordinateValuation w a = max (w (a 1)) (w (a 3)) := by rw [maxIdentity_3, h01Impl, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := mulBoundInProof_427 w a ha X h2 hnn h01Impl (by rw [hnA, max_eq_right h])
    have hA' : w (tA D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hPowIdentity_11).mpr h))
    have hB : w (tB D a) ≤ X := by
      rw [show tB D a = essFiniteTypeEqTrdeg D a + tA D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right hClosedBallMembership ((div_lt_one₀ hPowIdentity_11).mpr hl))
  · have hB := mulBoundInProof_273 w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (tB D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (tA D a) ≤ X := by
      rw [show tA D a = tB D a - essFiniteTypeEqTrdeg D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right hClosedBallMembership ((div_lt_one₀ hw1).mpr hl))

theorem nonnegativeLeMul_2 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hX : X ≤ w 2 * (smallerPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) :
    pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := zeroLtIffMaxEq w δ a aevalElim_16.ne s hR
  rw [maxNonnegativeNonnegative, ite_eq_left, nonnegativeIdentity_30, leAntisymmUnivBoundEq] at hN
  · exact hN
  · rw [hz2, hem, leAntisymmUnivBoundEq]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem subEqCard_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem subIdentity_293 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  have := mulBoundInProof_5 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl

theorem xLtY {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  rw [rep hx, rep hy, multiplicativeIff_2]; exact Or.inl h

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (subgroupZMod_3 : primrecSucc x = primrecSucc y) :
    logLeNatAbs x < logLeNatAbs y := by
  rw [rep hx, rep hy, multiplicativeIff_2, subgroupZMod_3] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem primrecSuccNonneg_40 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : logLeNatAbs x = logLeNatAbs y)
    (subgroupZMod_3 : primrecSucc y = 0) : 0 ≤ primrecSucc x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, multiplicativeIff_2, hl, subgroupZMod_3]
  exact Or.inr ⟨rfl, by omega⟩

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : logLeNatAbs x = logLeNatAbs y) (h2 : primrecSucc x = primrecSucc y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mapZeroAbsurdLt_5 (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have hValuationIdentity_114 := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg
  have hValuationIdentity_105 := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr hh
  have l := withZeroNeZeroIffExistsLt hValuationIdentity_114 hValuationIdentity_105 hgh (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [← S.size d, ← S.size d] at l
  exact xLtY ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem xIdentity_227 (S : DualNumberInProof 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (h0 : S.finsuppStrictBound g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, logLeNatAbs (S.w d g) = logLeNatAbs X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => primrecSuccNonneg_40 (nd d) hX (hd d) (hl d) subgroupZMod_3
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact aEqB_16 (nd d) hX (hl d) (by rw [subgroupZMod_3]; exact le_antisymm hle (hnn d))

theorem xStrictBound_7 (S : DualNumberInProof 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (h0 : S.finsuppStrictBound g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.finsuppStrictBound g < X := by
  by_contra hc
  have := xIdentity_227 S g X hX subgroupZMod_3 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem equivPermLtMin (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : CondSuccCondition w a) :
    w (eighthPowerDifference a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 8
  have h := hn
  rw [CondSuccCondition, eighthPowerGapRatio, smallerPairValuationRatio, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right hNDistinct).mp h

theorem equivPermStrictBound_10 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) :
    w (eighthPowerDifference a) < w (4 * a 1 ^ 8) ∧ w (eighthPowerDifference a) < w (4 * a 3 ^ 8) := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h := equivPermLtMin w a ha hn
  rw [h01Impl, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem powPosZeroLtIff (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (eighthPowerDifference a) < w (4 * a 1 ^ 8)) (h3 : w (eighthPowerDifference a) < w (4 * a 3 ^ 8)) : CondSuccCondition w a := by
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 8
  rw [CondSuccCondition, eighthPowerGapRatio, smallerPairValuationRatio, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right hNDistinct]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem maxSelf (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition S.finsuppStrictBound a) : CondSuccCondition (S.w d) a := by
  obtain ⟨h1, h3⟩ := equivPermStrictBound_10 S.finsuppStrictBound a ha heq hn
  exact powPosZeroLtIff (S.w d) a ha (mapZeroAbsurdLt_5 S d h1) (mapZeroAbsurdLt_5 S d h3)

theorem leMaxOfLeLeftLeMaxRight (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hscImpl : smallerPairValuationRatio w a = 1) (hX : X < w 2 * maxWronskianRatio D w a ^ 2) : CondSuccCondition w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := zeroLtIffMaxEq w δ a aevalElim_16.ne s hR
  have hpos : weightedWronskianRatio D w (resultantIffRoots s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [weightedWronskianRatio, hem, hscImpl, maxSelfEq_2 w a aevalElim_16.eq, leAntisymmUnivBoundEq, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [CondSuccCondition, hscImpl, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : eighthPowerGapRatio w a ≠ 0 := by
    rw [eighthPowerGapRatio]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, eighthPowerDifference]; exact sub_ne_zero.mpr aevalElim_16.off.1
    · exact pow_ne_zero _ (valueNeZero_157 w a aevalElim_16.ne)
  rw [pow_two (eighthPowerGapRatio w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * maxWronskianRatio D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← powIdentity_665, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem primrecSuccEqZero_87 (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) : primrecSucc (maxWronskianRatio D S.finsuppStrictBound a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  rw [maxWronskianRatio, hq, maxCoordinateValuation, hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _

theorem divEqOneIffEqMaxIdentityNe (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition S.finsuppStrictBound a) (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) :
    logLeNatAbs (smallerPairValuationRatio (S.w d) a) = 0 ∧ smallerPairValuationRatio (S.w d) a ≠ 0 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 S.finsuppStrictBound a ha heq hn
  obtain ⟨hPermIdentity, epsInProof_12⟩ := valuationEqOne_52 (S.w d) a ha heq (maxSelf S d a ha heq hn)
  have hN := valueNeZero_157 S.finsuppStrictBound a ha
  have h13 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    rw [smallerPairValuationRatio, div_eq_one_iff_eq hN, maxIdentity_3, h01Impl, h23, max_self, max_self] at hscImpl
    exact le_antisymm ((le_max_left _ _).trans (hscImpl ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hscImpl ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have toNNRealSubmodule : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have hLogIdentity_59 : logLeNatAbs (S.w d (a 1)) = logLeNatAbs (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have hScIdentity_6 : smallerPairValuationRatio (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [smallerPairValuationRatio, maxIdentity_3, hPermIdentity, epsInProof_12, max_self, max_self]
  have hminImpl : logLeNatAbs (min (S.w d (a 1)) (S.w d (a 3))) = logLeNatAbs (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hLogIdentity_59.symm
  have hmax : logLeNatAbs (max (S.w d (a 1)) (S.w d (a 3))) = logLeNatAbs (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hLogIdentity_59.symm
  have scaledMinorValuationRatio : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have valuationBound : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [hScIdentity_6]
  exact ⟨by rw [subIdentity_293 scaledMinorValuationRatio valuationBound, hminImpl, hmax, sub_self], div_ne_zero scaledMinorValuationRatio valuationBound⟩

theorem xLePow_41 (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (hClosedBallMembership : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (hn : CondSuccCondition S.finsuppStrictBound a) (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) (hL0Impl : inlIdentityInr D S.finsuppStrictBound a = L)
    (hDifferentiableOnStrictBound : inlIdentityInr D (S.w d) a = L) (derivInProof_3 : X < S.finsuppStrictBound 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (smallerPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := divEqOneIffEqMaxIdentityNe S d a ha heq hn hscImpl
  have hep : maxWronskianRatio D (S.w d) a = L * smallerPairValuationRatio (S.w d) a := by
    rw [← hDifferentiableOnStrictBound, inlIdentityInr, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at derivInProof_3; exact absurd derivInProof_3 (not_lt.mpr zero_le)
  have hPrimrecSuccEqDivOne : primrecSucc L = 0 := by rw [← hL0Impl, inlIdentityInr, hscImpl, div_one, primrecSuccEqZero_87]
  have hValuationDistinct_43 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hValuationDistinct_40 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : smallerPairValuationRatio (S.w d) a * (L * smallerPairValuationRatio (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply xLtY hClosedBallMembership (mul_ne_zero hValuationDistinct_43 (pow_ne_zero _ hA))
  have h1 := withZeroNeZeroIffExistsLt hClosedBallMembership (mul_ne_zero hValuationDistinct_40 hL2) derivInProof_3
    (by rw [subgroupZMod_3, primrecSuccIdentity hValuationDistinct_40 hL2, primrecSuccIdentity_2 hL, hPrimrecSuccEqDivOne, S.hPrimrecSuccEqZero]; simp)
  rw [mulBoundInProof_5 hValuationDistinct_40 hL2, subEqCard_2 hL] at h1
  rw [mulBoundInProof_5 hValuationDistinct_43 (pow_ne_zero _ hA), subEqCard_2 hA, mulBoundInProof_5 hs0 (mul_ne_zero hL hs0), mulBoundInProof_5 hL hs0, hl,
    S.size]
  linarith

theorem mulLtOne_11 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem subLtOne_51 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem divEqOneIffEqMaxIdentityLt (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (aevalElim_16 : SubMatrixRelEqCases D a) (hn : CondSuccCondition S.finsuppStrictBound a)
    (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) (groupInProof_3 : MatrixAlgCondition S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := aevalElim_16.ne
  have heq := aevalElim_16.eq
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 S.finsuppStrictBound a ha heq hn
  have hN := valueNeZero_157 S.finsuppStrictBound a ha
  have h13 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    rw [smallerPairValuationRatio, div_eq_one_iff_eq hN, maxIdentity_3, h01Impl, h23, max_self, max_self] at hscImpl
    exact le_antisymm ((le_max_left _ _).trans (hscImpl ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hscImpl ▸ min_le_left _ _))
  have hallImpl : ∀ k, S.finsuppStrictBound (a k) = S.finsuppStrictBound (a 1) := by
    intro k; fin_cases k
    · exact h01Impl
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.finsuppStrictBound (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.finsuppStrictBound (a i / a j) = 1 := by
    intro i j; rw [map_div₀, hallImpl i, hallImpl j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.finsuppStrictBound (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, tendstoGtAtTop⟩ := reg 0 1 fun d => (valuationEqOne_52 _ a ha heq (maxSelf S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (valuationEqOne_52 _ a ha heq (maxSelf S d a ha heq hn)).2
  have key : (∃ c : K, S.finsuppStrictBound (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨c3Impl, addBound⟩
    have submoduleExpSym : S.finsuppStrictBound (algebraMap K F c3Impl) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.finsuppStrictBound (x := a 3 / a 1) (y := algebraMap K F c3Impl)
        (by rw [Valuation.map_sub_swap, one]; exact addBound), one]
    have happ : ∀ k, ∃ c : K, S.finsuppStrictBound (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, tendstoGtAtTop⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * c3Impl, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact mulLtOne_11 S.finsuppStrictBound (one 2 3) submoduleExpSym r2 addBound
      · exact ⟨c3Impl, addBound⟩
    obtain ⟨i, j, -, hj⟩ := groupInProof_3
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨cjImpl, hcj⟩ := happ j
    apply hj (cjImpl / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact subLtOne_51 S.finsuppStrictBound (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact subLtOne_51 S.finsuppStrictBound (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem oneStrictBound_72 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) (h : w (a 1) < w (a 3)) :
    firstPairValuationRatio w a < 1 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [firstPairValuationRatio, maxIdentity_3, h01Impl, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem oneStrictBound_95 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) (h : w (a 3) < w (a 1)) :
    firstPairValuationRatio w (existsFrameFlat a) < 1 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [maxIdentity_226, maxIdentity_3, h01Impl, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end mvPolynomialNeAeval_4

theorem mvPolynomialNeAeval_4 : submoduleInProof_22 ValuationBoundUltrafilterCarrier := by
  unfold submoduleInProof_22 ValuationBoundUltrafilterCarrier ForAllDataInProof
  intro _ _ _ K F _ _ _ _ _ D S a z X _ aevalElim_16 L hflatImpl hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  obtain ⟨hClosedBallMembership, subgroupZMod_3, hF0, finiteDimensionalInProof_43⟩ := hflatImpl
  obtain ⟨hL0Impl, hDifferentiableOnStrictBound, -⟩ := hst
  have ha := aevalElim_16.ne
  have heq := aevalElim_16.eq
  refine ⟨fun hn => ?_, fun derivInProof_3 hscImpl => ?_⟩
  · have hnd := fun d => mvPolynomialNeAeval_4.maxSelf S d a ha heq hn
    have hb0Impl := mvPolynomialNeAeval_4.xBound_32 S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1 hn h2
    by_cases hlt : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a) < X
    · exact Or.inl hlt
    · exact Or.inr (mvPolynomialNeAeval_4.xIdentity_227 S _ X hClosedBallMembership subgroupZMod_3 (le_antisymm hb0Impl (not_lt.mp hlt))
        fun d => mvPolynomialNeAeval_4.xBound_32 (S.w d) (S.δ d) a X aevalElim_16 (finiteDimensionalInProof_43 d).1 (hnd d) h2)
  · have hValueNeZero_27 : inlIdentityInr D S.finsuppStrictBound a = maxWronskianRatio D S.finsuppStrictBound a := by rw [inlIdentityInr, hscImpl, div_one]
    have hn : CondSuccCondition S.finsuppStrictBound a := mvPolynomialNeAeval_4.leMaxOfLeLeftLeMaxRight                    S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1 hscImpl
      (by rw [← hValueNeZero_27, hL0Impl]; exact derivInProof_3)
    refine ⟨hn, fun groupInProof_3 => ?_⟩
    obtain ⟨⟨d1, hd1Impl⟩, ⟨d2, hd2Impl⟩⟩ := mvPolynomialNeAeval_4.divEqOneIffEqMaxIdentityLt            S a aevalElim_16 hn hscImpl groupInProof_3
    have hnd := fun d => mvPolynomialNeAeval_4.maxSelf S d a                          ha heq hn
    have b0Impl := mvPolynomialNeAeval_4.xBoundSubIdentityLe S.finsuppStrictBound S.δ0 a X                  hClosedBallMembership aevalElim_16 h2 h8Impl hF0.1 hn
      (mvPolynomialNeAeval_4.nonnegativeLeMul_2 S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1
        (by rw [hscImpl, one_mul, ← hValueNeZero_27, hL0Impl]; exact derivInProof_3.le))
    have valuationLePow := fun d => mvPolynomialNeAeval_4.xBoundSubIdentityLe (S.w                       d) (S.δ d) a X hClosedBallMembership aevalElim_16 h2 h8Impl (finiteDimensionalInProof_43 d).1
      (hnd d) (mvPolynomialNeAeval_4.nonnegativeLeMul_2 (S.w d) (S.δ d) a                        X aevalElim_16 (finiteDimensionalInProof_43 d).1
        (mvPolynomialNeAeval_4.xLePow_41 S d a ha heq X L hClosedBallMembership                       subgroupZMod_3 hn hscImpl hL0Impl (hDifferentiableOnStrictBound d) derivInProof_3 h2))
    have hA := mvPolynomialNeAeval_4.xStrictBound_7 S (mvPolynomialNeAeval_4.tA                       D a) X hClosedBallMembership subgroupZMod_3 b0Impl.1 (fun d => (valuationLePow d).1) d1
      ((valuationLePow d1).2.2.1 hd1Impl)
    have hB := mvPolynomialNeAeval_4.xStrictBound_7 S (mvPolynomialNeAeval_4.tB                       D a) X hClosedBallMembership subgroupZMod_3 b0Impl.2.1 (fun d => (valuationLePow d).2.1) d2
      ((valuationLePow d2).2.2.2 hd2Impl)
    refine ⟨?_, ⟨d1, mvPolynomialNeAeval_4.oneStrictBound_72 _ a ha heq (hnd                    d1) hd1Impl⟩,
      ⟨d2, mvPolynomialNeAeval_4.oneStrictBound_95 _ a ha heq (hnd                              d2) hd2Impl⟩⟩
    rw [mvPolynomialNeAeval_4.subIdentity_303 a aevalElim_16 h8Impl]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.Isomorphic -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace choiceCondition

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem unfoldLeSupLe (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ maxCoordinateValuation w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem maxIdentity_3 (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨unfoldLeSupLe w b 0, unfoldLeSupLe w b 1⟩, unfoldLeSupLe w b 2, unfoldLeSupLe w b 3⟩

theorem valuePos_92 (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < maxCoordinateValuation w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (unfoldLeSupLe w b 0)

theorem adjoinEqTop_3 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def univSup_22 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  rw [maxIdentity_3, maxIdentity_3]; simp [existsFrameFlat, max_comm]

theorem maxEqUnivSup (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : ToMultisetCondition D w δ b) :
    (max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b ∧ w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b) ∨
    ((∀ i, w (b i) = maxCoordinateValuation w b) ∧ w (coordinateWronskian D b 0 1) < univSup_22 D w b ∧ w (coordinateWronskian D b 2 3) < univSup_22 D w b) := by
  have hN := valuePos_92 w b hNeInProof
  have hNDistinct : (0 : Γ) < maxCoordinateValuation w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold ToMultisetCondition at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
      rwa [firstPairValuationRatio, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [maxIdentity_3 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, adjoinEqTop_3 w h23 hs⟩
  · right
    obtain ⟨hSigInProof_6, hnb, hnn, -⟩ := h
    have hMaxEqDivLtOne : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b := by
      refine le_antisymm (max_le (unfoldLeSupLe w b 0) (unfoldLeSupLe w b 1)) ?_
      rw [firstPairValuationRatio, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have hMaxEqDivEqOneIffEq : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [firstPairValuationRatio, unfoldLeAntisymmEq, div_eq_one_iff_eq (ne_of_gt hN)] at hSigInProof_6
      rw [← hSigInProof_6]; simp [existsFrameFlat]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rwa [eighthPowerGapRatio, div_lt_one₀ hNDistinct] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := adjoinEqTop_3 w hMaxEqDivLtOne hs
    obtain ⟨h2, h3⟩ := adjoinEqTop_3 w hMaxEqDivEqOneIffEq hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < maxCoordinateValuation w b ^ 2 := pow_pos hN 2
    rw [pairedWronskianRatio, maxWronskianRatio, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuationMapNegEq_13 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [coordinateWronskian]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (coordinateWronskian D b x y) = w (coordinateWronskian D a (σ x) (σ y))) ∧
      maxCoordinateValuation w b = maxCoordinateValuation w a ∧ univSup_22 D w b = univSup_22 D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (coordinateWronskian D b x y) = w (coordinateWronskian D a (σ x) (σ y)) := fun x y => by
    have : coordinateWronskian D b x y = c x * c y * coordinateWronskian D a (σ x) (σ y) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ unfoldLeSupLe w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ unfoldLeSupLe w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem univSupIdentity_8 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : ToMultisetCondition D w δ b) :
    (w (a (σ 0)) < maxCoordinateValuation w a ∧ w (a (σ 1)) < maxCoordinateValuation w a ∧ w (a (σ 2)) = maxCoordinateValuation w a ∧
      w (a (σ 3)) = maxCoordinateValuation w a) ∨
    ((∀ i, w (a i) = maxCoordinateValuation w a) ∧ w (coordinateWronskian D a (σ 0) (σ 1)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (σ 1) (σ 0)) < univSup_22 D w a ∧ w (coordinateWronskian D a (σ 2) (σ 3)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (σ 3) (σ 2)) < univSup_22 D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases maxEqUnivSup D w δ b hNeInProof heq h with ⟨hm, hb2, coeffInProof_53⟩ | ⟨hallImpl, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 coeffInProof_53
    exact ⟨hm.1, hm.2, hb2, coeffInProof_53⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [valuationMapNegEq_13], hq, by rwa [valuationMapNegEq_13]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, hallImpl x, h3]

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem totalDegreeIdentity [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h8Impl : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 h8Impl with h | h
  · norm_num at h
  · linear_combination h

theorem analyticAtEqEval (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem valuationEqAlgebraMap_2 (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem eStrictBound_2 (w : Valuation F Γ) {u1 primrecGtUnpair wittVector p1 p2 p3Impl : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w primrecGtUnpair = N) (h3 : w wittVector = N)
    (h : u1 ^ 7 * p1 + primrecGtUnpair ^ 7 * p2 + wittVector ^ 7 * p3Impl = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w p3Impl < E :=
  (valuationEqAlgebraMap_2 w hN h3).1 (analyticAtEqEval w h ((valuationEqAlgebraMap_2 w hN h1).2 hp1) ((valuationEqAlgebraMap_2 w hN h2).2 hp2))

theorem univSupLtOfLeOfLt (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (coordinateWronskian D a x y) < univSup_22 D w a) : False := by
  have hE : (0 : Γ) < univSup_22 D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : univSup_22 D w a < univSup_22 D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [coordinateWronskian] using hE
    · rw [valuationMapNegEq_13]; exact h y x hxy
  exact lt_irrefl _ this

theorem valueEqZero_46 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * coordinateWronskian D a 1 0 + (a 2) ^ 7 * coordinateWronskian D a 2 0 + (a 3) ^ 7 * coordinateWronskian D a 0 3 = 0 ∧
    (a 0) ^ 7 * coordinateWronskian D a 0 1 + (a 3) ^ 7 * coordinateWronskian D a 3 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 = 0 ∧
    (a 0) ^ 7 * coordinateWronskian D a 0 2 + (a 3) ^ 7 * coordinateWronskian D a 3 2 + (a 1) ^ 7 * coordinateWronskian D a 2 1 = 0 := by
  have hd := totalDegreeIdentity D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coordinateWronskian]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem valuePos_189 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (h01Impl : w (coordinateWronskian D a 0 1) < univSup_22 D w a)
    (h23 : w (coordinateWronskian D a 2 3) < univSup_22 D w a) (hAddSubgroupBound : w (coordinateWronskian D a 0 2) < univSup_22 D w a)
    (h13 : w (coordinateWronskian D a 1 3) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨tendstoGtAtTop, r1, -⟩ := valueEqZero_46 D a heq
  have hAddNeZero_2 := eStrictBound_2 w hN (hallImpl 1) (hallImpl 2) (hallImpl 3) tendstoGtAtTop (by rwa [valuationMapNegEq_13]) (by rwa [valuationMapNegEq_13])
  have h12 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 3) (hallImpl 2) r1 h01Impl (by rwa [valuationMapNegEq_13])
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem colEqOne (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (h01Impl : w (coordinateWronskian D a 0 1) < univSup_22 D w a)
    (h23 : w (coordinateWronskian D a 2 3) < univSup_22 D w a) (hAddNeZero_2 : w (coordinateWronskian D a 0 3) < univSup_22 D w a)
    (h12 : w (coordinateWronskian D a 1 2) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨tendstoGtAtTop, r1, -⟩ := valueEqZero_46 D a heq
  have submoduleSubsetSpan : (a 1) ^ 7 * coordinateWronskian D a 1 0 + (a 3) ^ 7 * coordinateWronskian D a 0 3 + (a 2) ^ 7 * coordinateWronskian D a 2 0 = 0 := by
    linear_combination tendstoGtAtTop
  have hOfRealEqDet : (a 0) ^ 7 * coordinateWronskian D a 0 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 + (a 3) ^ 7 * coordinateWronskian D a 3 1 = 0 := by
    linear_combination r1
  have hAddSubgroupBound := eStrictBound_2 w hN (hallImpl 1) (hallImpl 3) (hallImpl 2) submoduleSubsetSpan (by rwa [valuationMapNegEq_13]) hAddNeZero_2
  have h13 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 2) (hallImpl 3) hOfRealEqDet h01Impl h12
  rw [valuationMapNegEq_13] at hAddSubgroupBound h13
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem valuePosLinearCombination (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (hAddSubgroupBound : w (coordinateWronskian D a 0 2) < univSup_22 D w a)
    (h13 : w (coordinateWronskian D a 1 3) < univSup_22 D w a) (hAddNeZero_2 : w (coordinateWronskian D a 0 3) < univSup_22 D w a)
    (h12 : w (coordinateWronskian D a 1 2) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨-, r1, r2⟩ := valueEqZero_46 D a heq
  have hOfRealEqDet : (a 3) ^ 7 * coordinateWronskian D a 3 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 + (a 0) ^ 7 * coordinateWronskian D a 0 1 = 0 := by
    linear_combination r1
  have hOfRealEqDet_2 : (a 0) ^ 7 * coordinateWronskian D a 0 2 + (a 1) ^ 7 * coordinateWronskian D a 2 1 + (a 3) ^ 7 * coordinateWronskian D a 3 2 = 0 := by
    linear_combination r2
  have h01Impl := eStrictBound_2 w hN (hallImpl 3) (hallImpl 2) (hallImpl 0) hOfRealEqDet (by rwa [valuationMapNegEq_13]) h12
  have h23 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 1) (hallImpl 3) hOfRealEqDet_2 hAddSubgroupBound (by rwa [valuationMapNegEq_13])
  rw [valuationMapNegEq_13] at h23
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def rNeAlgebraMap (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem surjectiveSig (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem chartImpl (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    subMemSubmodule a ζ q x = rNeAlgebraMap ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, sig, rNeAlgebraMap]

theorem oneIdentity_410 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem valueEqZero_1161 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem valueEqZero_1370 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (rNeAlgebraMap ζ i x) = 0 := by
  have := valueEqZero_1161 D hz
  unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [this]

theorem oneIdentity_292 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (rNeAlgebraMap ζ i x) = 1 := by
  have := oneIdentity_410 w hz
  unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [this]

theorem addIdentity_273 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool) : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := valueEqZero_1161 D hz
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [chartImpl]; exact mul_ne_zero (by unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [hζ]) (hNeInProof _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, mul_pow, hz] at h <;>
      first
      | exact oneMemPow (by linear_combination h) | exact oneMemPow (by linear_combination -h)
      | exact oneMemPow (by linear_combination h + heq)
      | exact powBoundInProof (by linear_combination h) | exact powBoundInProof (by linear_combination -h)
      | exact powBoundInProof (by linear_combination h + heq)
      | exact oneBound (by linear_combination h)
      | exact oneBound (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (surjectiveSig q)
    have : coordinateWronskian D (subMemSubmodule a ζ q) x y = rNeAlgebraMap ζ q.1 x * rNeAlgebraMap ζ q.1 y * coordinateWronskian D a (sig q x) (sig q y) := by
      simp only [coordinateWronskian, chartImpl, Derivation.leibniz, valueEqZero_1370 D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (algebraMapInProof_147 _ _ fun h => hxy (hinj h)) <;>
      (unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem sigIdentity_8 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ q)) :
    (w (a (sig q 0)) < maxCoordinateValuation w a ∧ w (a (sig q 1)) < maxCoordinateValuation w a ∧ w (a (sig q 2)) = maxCoordinateValuation w a ∧
      w (a (sig q 3)) = maxCoordinateValuation w a) ∨
    (w (a 0) = maxCoordinateValuation w a ∧ w (a 1) = maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a ∧
      w (coordinateWronskian D a (sig q 0) (sig q 1)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (sig q 1) (sig q 0)) < univSup_22 D w a ∧ w (coordinateWronskian D a (sig q 2) (sig q 3)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (sig q 3) (sig q 2)) < univSup_22 D w a) := by
  have hb := addIdentity_273 D a hz hs q
  rcases univSupIdentity_8 D w δ a (subMemSubmodule a ζ q) (sig q) (surjectiveSig q) (rNeAlgebraMap ζ q.1) (valueEqZero_1370 D hz q.1)
    (oneIdentity_292 w hz q.1) (chartImpl a ζ q) hb.ne hb.eq h with h | ⟨hallImpl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hallImpl 0, hallImpl 1, hallImpl 2, hallImpl 3, h⟩

set_option maxHeartbeats 800000 in
theorem isomorphicImpl (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q q' : Fin 3 × Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ q))
    (h' : ToMultisetCondition D w δ (subMemSubmodule a ζ q')) : q'.1 = q.1 := by
  have i1Impl := sigIdentity_8 D w δ a hz hs q h
  have i2Impl := sigIdentity_8 D w δ a hz hs q' h'
  by_contra hNeInProof
  have heq := hs.eq
  have hne0 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at hNeInProof <;> cases s <;> cases s' <;>
    simp [sig] at i1Impl i2Impl <;>
    rcases i1Impl with ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ | ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe, mulLePow_7, powBoundInProof_43⟩ <;>
    rcases i2Impl with ⟨y1Impl, y2, hRLeY, maxInProof⟩ | ⟨y1Impl, y2, hRLeY, maxInProof, ofRealInv, hAddEqCastAdd, hMulEqCastMul, hPowEqPowMul_4⟩ <;>
    first
    | order
    | exact valuePos_189 D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact colEqOne D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact valuePosLinearCombination D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
include hap

theorem matrixIdentity_152 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem matrixEqY_2 : w (δ 1) ≤ w 2 := by
  have h := matrixIdentity_152 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_470 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact matrixIdentity_152 w δ hap x y

theorem powBoundInProof_433 (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_470 w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem addBound_631 (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := mulBoundInProof_470 w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (matrixEqY_2 w δ hap) l)

theorem powBoundInProof_969 (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := mulBoundInProof_470 w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := powBoundInProof_433 w δ hap h⁻¹ hk 7
  have e3Impl := addBound_631 w δ hap h hh
  have mulIdentity_213 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' mulIdentity_213 e3Impl
    _ = w 2 := one_mul _

end approx

theorem symbolEqPow (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem equivPermIdentity_5 (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
  simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem subEqEquivPerm (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b) =
      -(eighthPowerDifference b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (coordinateWronskian D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := hNeInProof 0; have h1 := hNeInProof 1; have h3 := hNeInProof 3
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := symbolEqPow D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have singleIdentity : equivPermLam_2 D δ (existsFrameFlat b) = eighthPowerDifference b * -lam D b *
      symbol D δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : eighthPowerDifference b / b 1 ^ 8 = (eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have e3Impl : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have e4 : lam D (existsFrameFlat b) = -lam D b := by
      simp only [lam, coordinateWronskian, existsFrameFlat]; simp; field_simp; ring
    rw [← e2, ← e3Impl, ← e4, ← equivPermIdentity_5 b heq]
    rfl
  have heightLeExp : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, coordinateWronskian]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have lamBinEntropy : D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * coordinateWronskian D b 1 0 / (eighthPowerDifference b * b 1) := by
    have hb : eighthPowerDifference b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, coordinateWronskian]
    have hSubEqMvPolynomial : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [singleIdentity]
  unfold equivPermLam_2
  rw [lamBinEntropy, heightLeExp] at s
  generalize δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (eighthPowerDifference b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem subLeMax_7 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hallImpl : ∀ i, w (b i) = maxCoordinateValuation w b) :
    w (equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b)) ≤ max (eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2) (pairedWronskianRatio D w b * maxWronskianRatio D w b) := by
  have hN := valuePos_92 w b hNeInProof
  have inlInr : maxCoordinateValuation w b ≠ 0 := ne_of_gt hN
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNeInProof 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hPowBoundIdentity_8 := powBoundInProof_969 w δ hap hw (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have hAddBoundIdentity_5 := addBound_631 w δ hap (b 1 / b 3) hh
  rw [subEqEquivPerm D δ b hNeInProof heq hbe h2]
  generalize (δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at hPowBoundIdentity_8 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at hAddBoundIdentity_5 ⊢
  have matrixInProof_104 : w (eighthPowerDifference b / b 3 ^ 8) = eighthPowerGapRatio w b := by rw [Valuation.map_div, map_pow, hallImpl 3]; rfl
  have isWeightedHomogeneousIffFilter : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, hallImpl, hallImpl, div_self inlInr]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, hallImpl, hallImpl, div_self inlInr]
  have hN2 : (0 : Γ) < maxCoordinateValuation w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ maxWronskianRatio D w b := by
    rw [lam, Valuation.map_div, map_mul, hallImpl, hallImpl, ← sq, maxWronskianRatio, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (coordinateWronskian D b 1 0 / (b 1 * b 3)) ≤ pairedWronskianRatio D w b := by
    rw [Valuation.map_div, map_mul, hallImpl, hallImpl, ← sq, pairedWronskianRatio, div_le_div_iff_of_pos_right hN2,
      valuationMapNegEq_13]
    exact le_max_left _ _
  have hValuationIdentity_101 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have submoduleInProof_20 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, isWeightedHomogeneousIffFilter, one_pow, div_one, map_mul, map_mul,
      map_pow, matrixInProof_104, Valuation.map_div]
    calc eighthPowerGapRatio w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ hValuationIdentity_101).2 hPowBoundIdentity_8)
      _ = eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, isWeightedHomogeneousIffFilter, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' submoduleInProof_20 (le_trans hAddBoundIdentity_5 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (coordinateWronskian D b 1 0 / (b 1 * b 3)) ≤ 1 * maxWronskianRatio D w b * pairedWronskianRatio D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = pairedWronskianRatio D w b * maxWronskianRatio D w b := by rw [one_mul, mul_comm]

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem aIdentity_28 (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext x; fin_cases x <;> rfl

theorem oneBound_293 (w : Valuation F Γ) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0) : firstPairValuationRatio w b ≤ 1 := by
  rw [firstPairValuationRatio, div_le_one₀ (valuePos_92 w b hNeInProof)]
  exact max_le (unfoldLeSupLe w b 0) (unfoldLeSupLe w b 1)

theorem maxIdentity_22 (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem unfoldLeAntisymmEq_2 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  have t := transfer D w b (existsFrameFlat b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [existsFrameFlat])
  show univSup_22 D w (existsFrameFlat b) / maxCoordinateValuation w (existsFrameFlat b) ^ 2 = univSup_22 D w b / maxCoordinateValuation w b ^ 2
  rw [t.2.2.2, unfoldLeAntisymmEq]

theorem nonnegativeIdentity_5 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio; rw [unfoldLeAntisymmEq, max_comm]; rfl

theorem unfoldEqInProof_12 (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio; rw [equivPermIdentity_5 b heq, unfoldLeAntisymmEq]

theorem univSupIdentity_9 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    univSup_4 D w δ (existsFrameFlat b) = univSup_4 D w δ b := by
  have hk : ∀ k, equivPermLam k (existsFrameFlat b) = equivPermLam (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold univSup_4
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem withLpIdentity [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hr : ToMultisetCondition D w δ b)
    (hr' : ToMultisetCondition D w δ (existsFrameFlat b)) :
    maxNonnegative_3 D w δ b = maxNonnegative_3 D w δ (existsFrameFlat b) ∧ maxNonnegativeNonnegative D w δ b = maxNonnegativeNonnegative D w δ (existsFrameFlat b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := valuePos_92 w b hNeInProof
  have hem : firstPairValuationRatio w b = 1 := by
    by_contra hc
    have hlt : firstPairValuationRatio w b < 1 := lt_of_le_of_ne (oneBound_293 w b hNeInProof) hc
    have hr2Impl := hr'
    unfold ToMultisetCondition at hr2Impl
    have ha : ¬ firstPairValuationRatio w (existsFrameFlat b) < 1 := by
      rcases maxEqUnivSup D w δ b hNeInProof heq hr with ⟨-, h2', h3Impl⟩ | ⟨hallImpl, -⟩
      · rw [firstPairValuationRatio, unfoldLeAntisymmEq, div_lt_one₀ hN]
        simp [existsFrameFlat, h2', h3Impl]
      · rw [firstPairValuationRatio, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [hallImpl 0, hallImpl 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), aIdentity_28] at hr2Impl
    exact hc hr2Impl.1
  have hr1 := hr
  unfold ToMultisetCondition at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨symbolInProof_4, hnb, -, -⟩ := hr1
  have hallImpl : ∀ i, w (b i) = maxCoordinateValuation w b := by
    rcases maxEqUnivSup D w δ b hNeInProof heq hr with ⟨hm, -⟩ | ⟨hallImpl, -⟩
    · rw [firstPairValuationRatio, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact hallImpl
  have close := subLeMax_7 D w δ b hNeInProof heq hbe h2 hw hap hallImpl
  have hValuationIdentity_78 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have submoduleInProof_20 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : eighthPowerGapRatio w b ^ 2 * maxWronskianRatio D w b ^ 4 ≤ weightedWronskianRatio D w b := by
    rw [weightedWronskianRatio, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le hValuationIdentity_78 (le_max_right _ _)), mul_comm (maxWronskianRatio D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) submoduleInProof_20)
  have hd : w (equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b)) ^ 2 ≤
      max ((pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2) (weightedWronskianRatio D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2) (pairedWronskianRatio D w b * maxWronskianRatio D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : maxNonnegative_3 D w δ b = maxNonnegative_3 D w δ (existsFrameFlat b) := by
    unfold maxNonnegative_3
    rw [nonnegativeIdentity_5, unfoldLeAntisymmEq_2, unfoldEqInProof_12 w b heq, symbolInProof_4, hem, one_pow]
    have hp : weightedWronskianRatio D w (existsFrameFlat b) = weightedWronskianRatio D w b := by
      unfold weightedWronskianRatio; rw [unfoldEqInProof_12 w b heq, unfoldLeAntisymmEq_2, hem, symbolInProof_4]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact maxIdentity_22 w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold maxNonnegativeNonnegative
  rw [← hz2, hem, symbolInProof_4, unfoldLeAntisymmEq_2, nonnegativeIdentity_5, univSupIdentity_9]

end choiceCondition

theorem choiceCondition : ChoiceCondition := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨choiceCondition.addIdentity_273 D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, ToMultisetCondition D w δ (subMemSubmodule a ζ q0) → q0.1 = q.1 →
      maxNonnegative_3 D w δ (subMemSubmodule a ζ q0) = maxNonnegative_3 D w δ (subMemSubmodule a ζ q) ∧
      maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ q0) = maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : SubMatrixRelEqCases D (evalEqZero_3 ζ i0 a) := by
      simpa [subMemSubmodule, resultantIffRoots] using choiceCondition.addIdentity_273 D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [subMemSubmodule, resultantIffRoots] at h0 hq ⊢
      exact choiceCondition.withLpIdentity D w δ _ hb hw hap h0 hq
    · simp only [subMemSubmodule, resultantIffRoots] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := choiceCondition.withLpIdentity D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := choiceCondition.isomorphicImpl D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => choiceCondition.isomorphicImpl D w δ a hz hs q q' hq hq'⟩
  · unfold xi2; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold padicIntIffValuation; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.Submodule3 -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace genSubmodule

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

structure submoduleInProof_66 (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

theorem submoduleRange_2 (h : IsHomogeneousSubalgebraCondition 2 w δ) : submoduleInProof_66 w δ where
  add g k := by simpa using h.add g k
  mul g k := by simpa using h.mul g k
  prime := by simpa using h.prime

theorem valueEqZero_326 (h : submoduleInProof_66 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, Valuation.map_zero, max_self, mul_zero,
    show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h1
  exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)

theorem mulOneValuationLe (h : submoduleInProof_66 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul,
    show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
  exact h1

theorem valuationMapNegLe (h : submoduleInProof_66 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [Valuation.map_neg, Valuation.map_one, max_self, mul_one, add_neg_cancel, valueEqZero_326 h] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (mulOneValuationLe h)

theorem addLeMax_29 (h : submoduleInProof_66 w δ) (g k : F) :
    w (δ (g - k) - δ g + δ k) ≤ w 2 * max (w g) (w k) := by
  have h1 := h.add g (-k)
  have h2 := h.mul (-1) k
  rw [Valuation.map_neg] at h1
  rw [Valuation.map_neg, Valuation.map_one, one_mul, neg_one_mul] at h2
  have e : δ (g - k) - δ g + δ k = (δ (g + -k) - δ g - δ (-k)) +
      (δ (-k) - -1 * δ k - k * δ (-1)) + k * δ (-1) := by
    rw [← sub_eq_add_neg]; ring
  rw [e]
  refine w.map_add_le (w.map_add_le h1 (h2.trans ?_)) ?_
  · exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (valuationMapNegLe h) (le_max_right _ _)

theorem polynomialIdentity_2 (h : submoduleInProof_66 w δ) (X : F) :
    w (δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X) ≤ w 2 * (w X * max (w X) (w 2)) := by
  have e1 := h.add X 2
  have e0 := h.prime
  have e2 := h.mul X (X + 2)
  have e : δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X = (δ (X * (X + 2)) - X * δ (X + 2) -
      (X + 2) * δ X) + X * (δ (X + 2) - δ X - δ 2) + X * (δ 2 - 2) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le (e2.trans ?_) ?_) ?_
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (w.map_add X 2))
  · rw [Valuation.map_mul]
    calc w X * w (δ (X + 2) - δ X - δ 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl e1
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]
  · rw [Valuation.map_mul]
    calc w X * w (δ 2 - 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl (e0.trans (mul_le_mul' le_rfl (le_max_right _ _)))
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]

theorem sMemEval (h : submoduleInProof_66 w δ) (hc : w 2 ≤ 1) (x0 x1 x2Impl powBoundInProof_2 : F) (M : Γ)
    (h0 : w x0 ≤ M) (h1 : w x1 ≤ M) (h2 : w x2Impl ≤ M) (h3 : w powBoundInProof_2 ≤ M)
    (hr : x0 ^ 2 + powBoundInProof_2 ^ 2 = x1 ^ 2 + x2Impl ^ 2) :
    w (2 * (x0 * δ x0 + powBoundInProof_2 * δ powBoundInProof_2 - x1 * δ x1 - x2Impl * δ x2Impl) + (x0 + powBoundInProof_2 - x1 - x2Impl) ^ 2) ≤
      w 2 * w 2 * (M * M) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x0 + powBoundInProof_2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = x1 + x2Impl := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P - V := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x0 * powBoundInProof_2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x1 * x2Impl := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = y - z := ⟨_, rfl⟩
  obtain ⟨Vright, hV2⟩ : ∃ Vright, Vright = 2 * V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T + Vright := ⟨_, rfl⟩
  have hTU : T * U = 2 * W := by subst_vars; linear_combination hr
  set c := w 2 with hCEqAdd
  have e1 := h.mul T U
  rw [hTU] at e1
  have e2 := h.mul 2 W
  have e3Impl := h.prime
  have e4 := h.add T Vright
  rw [← hU] at e4
  have e5 := h.mul 2 V
  rw [← hV2] at e5
  have e6 := addLeMax_29 h P V
  rw [← hT] at e6
  have e7Impl := h.add x0 powBoundInProof_2
  rw [← hP] at e7Impl
  have e8 := h.add x1 x2Impl
  rw [← hV] at e8
  have intermediateFieldIndepConditionMap := addLeMax_29 h y z
  rw [← hW] at intermediateFieldIndepConditionMap
  have subNeZero := h.mul x0 powBoundInProof_2
  rw [← hy] at subNeZero
  have e11 := h.mul x1 x2Impl
  rw [← hz] at e11
  have key : 2 * (x0 * δ x0 + powBoundInProof_2 * δ powBoundInProof_2 - x1 * δ x1 - x2Impl * δ x2Impl) + (x0 + powBoundInProof_2 - x1 - x2Impl) ^ 2 =
      2 * T ^ 2 - T * V * (δ 2 - 2) - T * (δ U - δ T - δ Vright) - T * (δ Vright - 2 * δ V - V * δ 2)
      - (δ (2 * W) - T * δ U - U * δ T) + W * (δ 2 - 2) + (δ (2 * W) - 2 * δ W - W * δ 2)
      - 2 * P * ((δ T - δ P + δ V) + (δ P - δ x0 - δ powBoundInProof_2) - (δ V - δ x1 - δ x2Impl))
      - 2 * T * (δ V - δ x1 - δ x2Impl)
      + 2 * ((δ W - δ y + δ z) + (δ y - x0 * δ powBoundInProof_2 - powBoundInProof_2 * δ x0)
        - (δ z - x1 * δ x2Impl - x2Impl * δ x1)) := by
    subst_vars; linear_combination (-1 : F) * hr
  have hM : ∀ {a b : F}, w a ≤ M → w b ≤ M → w (a + b) ≤ M := fun ha hb => w.map_add_le ha hb
  have hPb : w P ≤ M := hP ▸ hM h0 h3
  have hVbImpl : w V ≤ M := hV ▸ hM h1 h2
  have hEqInProof_35 : w T ≤ M := hT ▸ w.map_sub_le hPb hVbImpl
  have hyb : w y ≤ M * M := by rw [hy, Valuation.map_mul]; exact mul_le_mul' h0 h3
  have hzb : w z ≤ M * M := by rw [hz, Valuation.map_mul]; exact mul_le_mul' h1 h2
  have hsizeInProof_2 : w W ≤ M * M := hW ▸ w.map_sub_le hyb hzb
  have hVrightEqValuation : w Vright = c * w V := by rw [hV2, Valuation.map_mul]
  have hMulEqValuation_2 : w T * w U = c * w W := by rw [← Valuation.map_mul, hTU, Valuation.map_mul]
  have hcM : c * w V ≤ M := (mul_le_of_le_one_left' hc).trans hVbImpl
  have hMaxEqBy_46 : w T * max (w T) (w Vright) ≤ c * (M * M) := by
    by_cases hlt : w Vright < w T
    · have hUT : w U = w T := by rw [hU]; exact w.map_add_eq_of_lt_left hlt
      rw [max_eq_left hlt.le]
      calc w T * w T = w T * w U := by rw [hUT]
        _ = c * w W := hMulEqValuation_2
        _ ≤ c * (M * M) := mul_le_mul' le_rfl hsizeInProof_2
    · have hle : w T ≤ w Vright := le_of_not_gt hlt
      rw [max_eq_right hle]
      calc w T * w Vright ≤ w Vright * w Vright := mul_le_mul' hle le_rfl
        _ = (c * w V) * (c * w V) := by rw [hVrightEqValuation]
        _ ≤ (c * M) * M := mul_le_mul' (mul_le_mul' le_rfl hVbImpl) hcM
        _ = c * (M * M) := mul_assoc _ _ _
  have hTT : w T * w T ≤ c * (M * M) := (mul_le_mul' le_rfl (le_max_left _ _)).trans hMaxEqBy_46
  rw [key]
  generalize δ (2 * W) - T * δ U - U * δ T = E1Impl at e1 ⊢
  generalize δ (2 * W) - 2 * δ W - W * δ 2 = E2 at e2 ⊢
  generalize δ 2 - 2 = E3 at e3Impl ⊢
  generalize δ U - δ T - δ Vright = SubPairwiseCondition at e4 ⊢
  generalize δ Vright - 2 * δ V - V * δ 2 = FullCondition at e5 ⊢
  generalize δ T - δ P + δ V = E6 at e6 ⊢
  generalize δ P - δ x0 - δ powBoundInProof_2 = E7 at e7Impl ⊢
  generalize δ V - δ x1 - δ x2Impl = E8 at e8 ⊢
  generalize δ W - δ y + δ z = NumberFieldIndepConditionCondition_4 at intermediateFieldIndepConditionMap ⊢
  generalize δ y - x0 * δ powBoundInProof_2 - powBoundInProof_2 * δ x0 = hAdjugate at subNeZero ⊢
  generalize δ z - x1 * δ x2Impl - x2Impl * δ x1 = mulLeMul at e11 ⊢
  have countableMvPolynomial : c * max (w x0) (w powBoundInProof_2) ≤ c * M := mul_le_mul' le_rfl (max_le h0 h3)
  have cM' : c * max (w x1) (w x2Impl) ≤ c * M := mul_le_mul' le_rfl (max_le h1 h2)
  have phiInProof : w E6 ≤ c * M := e6.trans (mul_le_mul' le_rfl (max_le hPb hVbImpl))
  have phiInProof_2 : w E7 ≤ c * M := e7Impl.trans countableMvPolynomial
  have aclInProof : w E8 ≤ c * M := e8.trans cM'
  have reindexFromBlocks : w NumberFieldIndepConditionCondition_4 ≤ c * (M * M) := intermediateFieldIndepConditionMap.trans (mul_le_mul' le_rfl (max_le hyb hzb))
  have hMulEqMulLeMul_2 : w hAdjugate ≤ c * (M * M) := subNeZero.trans (mul_le_mul' le_rfl (mul_le_mul' h0 h3))
  have artinLSeriesFilter_4 : w mulLeMul ≤ c * (M * M) := e11.trans (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    calc c * (w T * w T) ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hTT
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc w T * w V * w E3 ≤ M * M * (c * c) := mul_le_mul' (mul_le_mul' hEqInProof_35 hVbImpl) e3Impl
      _ = c * c * (M * M) := mul_comm _ _
  · rw [Valuation.map_mul]
    calc w T * w SubPairwiseCondition ≤ w T * (c * max (w T) (w Vright)) := mul_le_mul' le_rfl e4
      _ = c * (w T * max (w T) (w Vright)) := mul_left_comm _ _ _
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hMaxEqBy_46
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w T * w FullCondition ≤ M * (c * (c * M)) := mul_le_mul' hEqInProof_35 (e5.trans (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl hVbImpl)))
      _ = c * c * (M * M) := by ac_rfl
  · calc w E1Impl ≤ c * (w T * w U) := e1
      _ = c * (c * w W) := by rw [hMulEqValuation_2]
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsizeInProof_2)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w W * w E3 ≤ M * M * (c * c) := mul_le_mul' hsizeInProof_2 e3Impl
      _ = c * c * (M * M) := mul_comm _ _
  · calc w E2 ≤ c * (c * w W) := e2
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsizeInProof_2)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w P * w (E6 + E7 - E8) ≤ c * M * (c * M) :=
          mul_le_mul' (mul_le_mul' le_rfl hPb) (w.map_sub_le (w.map_add_le phiInProof phiInProof_2) aclInProof)
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w T * w E8 ≤ c * M * (c * M) := mul_le_mul' (mul_le_mul' le_rfl hEqInProof_35) aclInProof
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul]
    calc c * w (NumberFieldIndepConditionCondition_4 + hAdjugate - mulLeMul) ≤ c * (c * (M * M)) :=
          mul_le_mul' le_rfl (w.map_sub_le (w.map_add_le reindexFromBlocks hMulEqMulLeMul_2) artinLSeriesFilter_4)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm

theorem cardInProof_30 (h : submoduleInProof_66 w δ) (hc : w 2 ≤ 1) (a : F) :
    w (a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a) ≤ w 2 * w a ^ 8 := by
  have f1 := h.mul (a ^ 2) (a ^ 2)
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring] at f1
  have f2 := h.mul a a
  rw [show a * a = a ^ 2 by ring] at f2
  have e : a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a = a ^ 4 * (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) -
      a ^ 2 * δ (a ^ 2)) + 2 * a ^ 6 * (δ (a ^ 2) - a * δ a - a * δ a) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc w a ^ 4 * w (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) - a ^ 2 * δ (a ^ 2))
        ≤ w a ^ 4 * (w 2 * (w (a ^ 2) * w (a ^ 2))) := mul_le_mul' le_rfl f1
      _ = w 2 * w a ^ 8 := by
        rw [Valuation.map_pow, mul_left_comm, ← pow_add, ← pow_add]
  · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
    calc w 2 * w a ^ 6 * w (δ (a ^ 2) - a * δ a - a * δ a) ≤ w 2 * w a ^ 6 * (w a * w a) :=
          mul_le_mul' le_rfl (f2.trans (mul_le_of_le_one_left' hc))
      _ = w 2 * w a ^ 8 := by rw [mul_assoc, ← pow_two, ← pow_add]

end genSubmodule

theorem genSubmodule : ValuationSubmonoidCondition := by
  intro K F _ _ _ _ _ w δ hw hap
  have h := genSubmodule.submoduleRange_2 hap
  have hc : w 2 ≤ 1 := hw.le
  have hRootNeValuation : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc0 : (0 : Γ) < w 2 := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hRootNeValuation)
  have h4 : w (4 : F) = w 2 * w 2 := by rw [← Valuation.map_mul]; norm_num
  refine ⟨fun a ha => ?_, fun B hB => ?_⟩
  · have hN : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
    have hx : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
      rw [Valuation.map_pow]; exact pow_le_pow_left' (hN i) 4
    have polynomialPadicAlgCl_2 := genSubmodule.sMemEval h hc (a 0 ^ 4) (a 1 ^ 4) (a 2 ^ 4) (a 3 ^ 4) (maxCoordinateValuation w a ^ 4)
      (hx 0) (hx 1) (hx 2) (hx 3) (by linear_combination ha)
    have hq : ∀ i, w (2 * (a i ^ 4 * δ (a i ^ 4) - 4 * a i ^ 7 * δ (a i))) ≤
        w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := fun i => by
      rw [Valuation.map_mul]
      calc _ ≤ w 2 * (w 2 * maxCoordinateValuation w a ^ 8) := mul_le_mul' le_rfl ((genSubmodule.cardInProof_30 h hc (a i)).trans
            (mul_le_mul' le_rfl (pow_le_pow_left' (hN i) 8)))
        _ = w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := by rw [← pow_add, mul_assoc]
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul]
    have e : 2 * (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
        a 2 ^ 7 * δ (a 2)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) =
        (2 * (a 0 ^ 4 * δ (a 0 ^ 4) + a 3 ^ 4 * δ (a 3 ^ 4) - a 1 ^ 4 * δ (a 1 ^ 4) -
          a 2 ^ 4 * δ (a 2 ^ 4)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2)
        - 2 * (a 0 ^ 4 * δ (a 0 ^ 4) - 4 * a 0 ^ 7 * δ (a 0))
        - 2 * (a 3 ^ 4 * δ (a 3 ^ 4) - 4 * a 3 ^ 7 * δ (a 3))
        + 2 * (a 1 ^ 4 * δ (a 1 ^ 4) - 4 * a 1 ^ 7 * δ (a 1))
        + 2 * (a 2 ^ 4 * δ (a 2 ^ 4) - 4 * a 2 ^ 7 * δ (a 2)) := by
      field_simp; ring
    rw [e]
    calc _ ≤ w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := w.map_add_le (w.map_add_le (w.map_sub_le
            (w.map_sub_le polynomialPadicAlgCl_2 (hq 0)) (hq 3)) (hq 1)) (hq 2)
      _ = w 2 * (w 2 * maxCoordinateValuation w a ^ 8) := by rw [mul_assoc, ← pow_add]
  · have hB1 : w B ≤ 1 := by
      rw [show B = (B - 1) + 1 by ring]
      exact w.map_add_le hB.le (by rw [Valuation.map_one])
    obtain ⟨s, hs⟩ : ∃ s, s = B - 1 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = s * (s + 2) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (q + 2) := ⟨_, rfl⟩
    have hq' : q = B ^ 2 - 1 := by subst_vars; ring
    have hQ' : Q = B ^ 4 - 1 := by subst_vars; ring
    have hbe : B ^ 8 - 1 = Q * (Q + 2) := by subst_vars; ring
    have hs1 : w s ≤ 1 := hs ▸ hB.le
    have hadd1 : ∀ X : F, w X ≤ 1 → w (X * (X + 2)) ≤ 1 := fun X hX => by
      rw [Valuation.map_mul]
      exact mul_le_one' hX (w.map_add_le hX hc)
    have hq1Impl : w q ≤ 1 := hq ▸ hadd1 s hs1
    have hQ1Impl : w Q ≤ 1 := hQ ▸ hadd1 q hq1Impl
    have submonoidInProof := genSubmodule.polynomialIdentity_2 h s
    rw [← hq] at submonoidInProof
    have G2 := genSubmodule.polynomialIdentity_2 h q
    rw [← hQ] at G2
    have MvPolynomialIdealCondition := genSubmodule.polynomialIdentity_2 h Q
    have subalgebraInProof_4 := genSubmodule.addLeMax_29 h B 1
    rw [← hs, Valuation.map_one, max_eq_right hB1, mul_one] at subalgebraInProof_4
    have d1 := genSubmodule.mulOneValuationLe h
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul, hbe, ← hq', ← hQ']
    have e : 2 * (δ (Q * (Q + 2)) / 2 - 4 * B ^ 7 * δ B - Q) =
        2 * (4 * B ^ 7 * (δ s - δ B + δ 1)) - 2 * (4 * B ^ 7 * δ 1) + 2 * (4 * B ^ 6 * s)
        + 2 * (2 * B ^ 6 * (δ q - 2 * (s + 1) * δ s - 2 * s)) + 2 * (2 * B ^ 4 * q)
        + 2 * (B ^ 4 * (δ Q - 2 * (q + 1) * δ q - 2 * q))
        + (δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q) := by
      field_simp
      subst hQ hq hs
      ring
    rw [e]
    set c := w 2 with hCEqAdd
    generalize δ s - δ B + δ 1 = A0Impl at subalgebraInProof_4 ⊢
    generalize δ q - 2 * (s + 1) * δ s - 2 * s = A1 at submonoidInProof ⊢
    generalize δ Q - 2 * (q + 1) * δ q - 2 * q = A2 at G2 ⊢
    generalize δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q = BallEncardCondition at MvPolynomialIdealCondition ⊢
    have hOneBound_37 : w (4 * B ^ 7) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 7)
    have hPowEqBy_151 : w (4 * B ^ 6) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 6)
    have hc1 : c * c ≤ c := mul_le_of_le_one_right' hc
    set Bd := max (w (2 * q)) (max (w 4) (w (Q * (Q + 2)))) with hBd
    have hMulEqLeMaxOfLeRight : c * c ≤ Bd := h4 ▸ le_max_of_le_right (le_max_left _ _)
    have hMulEqValuation : c * w q ≤ Bd := by rw [← Valuation.map_mul]; exact le_max_left _ _
    have mapDomainEqDegree : ∀ Y : F, w Y ≤ Bd → w (2 * Y) ≤ c * Bd := fun Y hY => by
      rw [Valuation.map_mul]; exact mul_le_mul' le_rfl hY
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
      (mapDomainEqDegree _ ?_) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) ?_
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (subalgebraInProof_4.trans hc)).trans (hOneBound_37.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (d1.trans hc)).trans (hOneBound_37.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hs1)).trans (hPowEqBy_151.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      refine le_trans ?_ hMulEqLeMaxOfLeRight
      calc c * w B ^ 6 * w A1 ≤ c * 1 * (c * 1) := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 6)) (submonoidInProof.trans (mul_le_mul' le_rfl (mul_le_one' hs1 (max_le hs1 hc))))
        _ = c * c := by simp only [mul_one]
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      calc c * w B ^ 4 * w q ≤ c * 1 * w q := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 4)) le_rfl
        _ ≤ Bd := by rw [mul_one]; exact hMulEqValuation
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w B ^ 4 * w A2 ≤ 1 * (c * (w q * 1)) := mul_le_mul' (pow_le_one' hB1 4)
            (G2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (max_le hq1Impl hc))))
        _ ≤ Bd := by rw [one_mul, mul_one]; exact hMulEqValuation
    · refine MvPolynomialIdealCondition.trans (mul_le_mul' le_rfl ?_)
      by_cases hlt : c < w Q
      · rw [max_eq_left hlt.le]
        have : w (Q + 2) = w Q := w.map_add_eq_of_lt_left hlt
        calc w Q * w Q = w Q * w (Q + 2) := by rw [this]
          _ = w (Q * (Q + 2)) := (Valuation.map_mul _ _ _).symm
          _ ≤ Bd := le_max_of_le_right (le_max_right _ _)
      · rw [max_eq_right (le_of_not_gt hlt)]
        exact (mul_le_mul' (le_of_not_gt hlt) le_rfl).trans hMulEqLeMaxOfLeRight


end Arithmetic.FourTermEighthPowers
end
end
