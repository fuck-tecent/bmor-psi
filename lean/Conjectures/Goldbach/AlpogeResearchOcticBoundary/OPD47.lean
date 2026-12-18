import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.ValuationMaxSelf -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace charZeroCharZeroOfInjectiveAlgebra_28

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, logLeNatAbs, primrecSucc, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem submoduleEqY {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, multiplicativeIdentity hx⟩

theorem multiplicativeEqR (r : ℝ) (n : ℤ) : logLeNatAbs (mk r n) = r := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) : primrecSucc (mk r n) = -n := by
  simp [primrecSucc, mk]

theorem toLexIff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem valuationEq : (1 : Γ) = mk 0 0 := rfl

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ logLeNatAbs x < logLeNatAbs y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := submoduleEqY hx
    obtain ⟨r', n', rfl⟩ := submoduleEqY hy
    simp only [multiplicativeEqR] at h
    exact toLexIff.mpr (Or.inl h)

theorem valueNeg {x : Γ} (hx : x ≠ 0) (h0 : primrecSucc x = 0) (h : x < 1) : logLeNatAbs x < 0 := by
  obtain ⟨r, n, rfl⟩ := submoduleEqY hx
  simp only [primrecSuccIdentity_3] at h0
  have : n = 0 := by omega
  subst this
  rw [valuationEq, toLexIff] at h
  simp only [multiplicativeEqR]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem oneStrictBound_106 (S : DualNumberInProof 2 K F D) {g : F} (hg : S.finsuppStrictBound g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have hNeInProof : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := valueNeg hNeInProof (S.hPrimrecSuccEqZero g) hg
  refine xLtY one_ne_zero (Or.inr ?_)
  rw [S.size d g, valuationEq, multiplicativeEqR]
  exact hl

omit [Field F] in
theorem aIdentity_28 (a : Fin 4 → F) : existsFrameFlat (existsFrameFlat a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem aIdentityEq (s : Bool) (a : Fin 4 → F) : resultantIffRoots s (existsFrameFlat a) = resultantIffRoots (!s) a := by
  cases s <;> simp [resultantIffRoots, aIdentity_28]

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 1)

def equivPerm (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem equivPermIdentity_10 (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D (existsFrameFlat a) i j = coordinateWronskian D a (equivPerm i) (equivPerm j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem unfoldLeAntisymmEq_2 (w : Valuation F Γ) (a : Fin 4 → F) : maxWronskianRatio D w (existsFrameFlat a) = maxWronskianRatio D w a := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [equivPermIdentity_10]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (equivPerm q.1, equivPerm q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : coordinateWronskian D a q.1 q.2 = coordinateWronskian D (existsFrameFlat a) (equivPerm q.1) (equivPerm q.2) := by
      rw [equivPermIdentity_10]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat a) q.1 q.2))
      (Finset.mem_univ (equivPerm q.1, equivPerm q.2))

theorem minMaxEq (w : Valuation F Γ) (a : Fin 4 → F) : smallerPairValuationRatio w (existsFrameFlat a) = smallerPairValuationRatio w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / maxCoordinateValuation w (existsFrameFlat a) = _
  rw [unfoldLeAntisymmEq, min_comm]; rfl

theorem nonnegativeIdentity_5 (w : Valuation F Γ) (a : Fin 4 → F) : pairedWronskianRatio D w (existsFrameFlat a) = pairedWronskianRatio D w a := by
  show max (w (coordinateWronskian D a 2 3)) (w (coordinateWronskian D a 0 1)) / maxCoordinateValuation w (existsFrameFlat a) ^ 2 = _
  rw [unfoldLeAntisymmEq, max_comm]; rfl

theorem equivPermIdentity_5 {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    eighthPowerDifference (existsFrameFlat a) = eighthPowerDifference a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem unfoldEqInProof_12 (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    eighthPowerGapRatio w (existsFrameFlat a) = eighthPowerGapRatio w a := by
  unfold eighthPowerGapRatio; rw [equivPermIdentity_5 h, unfoldLeAntisymmEq]

theorem lamIdentity_92 (a : Fin 4 → F) : lam D (existsFrameFlat a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem notNotInProof_3 {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : MaxNonnegativeFullCondition D w δ a X) : MaxNonnegativeFullCondition D w δ (existsFrameFlat a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [aIdentityEq, Bool.not_not]

theorem lamAlgebraMap {S : DualNumberInProof 2 K F D} {a : Fin 4 → F} {L : Γ} (h : EtaleCoordinatesCondition_4 S a L) :
    EtaleCoordinatesCondition_4 S (existsFrameFlat a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [inlIdentityInr, unfoldLeAntisymmEq_2, minMaxEq]
  · rw [← h2 d]; simp only [inlIdentityInr, unfoldLeAntisymmEq_2, minMaxEq]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (existsFrameFlat a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [lamIdentity_92, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem valuationMapNegEq_6 {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : eighthPowerGapRatio w a ≠ smallerPairValuationRatio w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra hNeInProof
  have h8Impl : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (eighthPowerDifference a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ h8Impl, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have hSubEqMvPolynomial : w (eighthPowerDifference a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : eighthPowerDifference a = a 2 ^ 8 - a 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ hSubEqMvPolynomial) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold eighthPowerGapRatio smallerPairValuationRatio
  rw [hbe, min_eq_left hle, div_pow]

theorem yEqX_2 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem mulLeAdd_7 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem mulEqOne_8 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := mulLeAdd_7 hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (yEqX_2 hap) h1)

theorem addBound_377 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := mulLeAdd_7 hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem mapMulMulLeOfLeOneLeftLe_2 {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem powBoundInProof_1259 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := addBound_377 hap (pow_ne_zero 4 hx)
  have B := addBound_377 hap (pow_ne_zero 2 hx)
  have C := addBound_377 hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((mapMulMulLeOfLeOneLeftLe_2 hw).1.trans hw.le)).trans C

theorem powBoundInProof_1514 {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := mulLeAdd_7 hap hg (pow_ne_zero 8 hu)
  have B := powBoundInProof_1259 hap hw hu
  have C := mulEqOne_8 hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((mapMulMulLeOfLeOneLeftLe_2 hw).2.trans hw.le)).trans C

theorem subEqEquivPerm [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hNeInProof : ∀ i, a i ≠ 0) (hb : eighthPowerDifference a ≠ 0) :
    equivPermLam_2 D δ (existsFrameFlat a) - equivPermLam_2 D δ a =
      eighthPowerDifference a * lam D a ^ 2 * (δ (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (eighthPowerDifference a / a 3 ^ 8) / (eighthPowerDifference a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        coordinateWronskian D a 0 1 * coordinateWronskian D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := hNeInProof 0; have h1 := hNeInProof 1; have h3 := hNeInProof 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : eighthPowerDifference a / a 1 ^ 8 = eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : equivPermLam_2 D δ (existsFrameFlat a) = eighthPowerDifference a * -lam D a *
      symbol D δ (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← lamIdentity_92, ← e2, ← e1, ← equivPermIdentity_5 heq]; rfl
  rw [hx]
  unfold equivPermLam_2 symbol
  generalize δ (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = primrecGtUnpair
  generalize δ (eighthPowerDifference a / a 3 ^ 8) = wittVector
  generalize δ (a 1 / a 3) = u4
  have e3Impl : eighthPowerDifference a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = eighthPowerDifference a / a 1 ^ 8 := by field_simp
  rw [← e1, e3Impl]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam coordinateWronskian eighthPowerDifference at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem subLtX [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hNeInProof : ∀ i, a i ≠ 0) (hbe : eighthPowerDifference a ≠ 0) (hp : coordinateWronskian D a 0 1 ≠ 0) (hZImpl : MaxNonnegativeFullCondition D w δ a X)
    (h01Impl : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : eighthPowerGapRatio w a ≠ smallerPairValuationRatio w a ^ 8) : w (equivPermLam_2 D δ (existsFrameFlat a) - equivPermLam_2 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : maxCoordinateValuation w a = w (a 2) := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← h01Impl]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have hscImpl : smallerPairValuationRatio w a = w (a 0 / a 2) := by
    unfold smallerPairValuationRatio; rw [← h01Impl, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : firstPairValuationRatio w a = w (a 0 / a 2) := by unfold firstPairValuationRatio; rw [← h01Impl, max_self, hN, map_div₀]
  have detFinThree_17 : firstPairValuationRatio w (existsFrameFlat a) = 1 := by
    show max (w (a 2)) (w (a 3)) / maxCoordinateValuation w (existsFrameFlat a) = 1
    rw [unfoldLeAntisymmEq, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : eighthPowerGapRatio w a = w (eighthPowerDifference a / a 2 ^ 8) := by unfold eighthPowerGapRatio; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have hPowEqTrans : w (eighthPowerDifference a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← h01Impl, max_self]
  have hlt : w (eighthPowerDifference a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne hPowEqTrans (by rw [← hnb, ← hscImpl]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (coordinateWronskian D a q.1 q.2))
  have hmax : ∀ i j, w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hAevalEqPow : w (coordinateWronskian D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (coordinateWronskian D a q.1 q.2) ≠ 0 := fun h0 => hAevalEqPow (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have hq0Impl : coordinateWronskian D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : maxWronskianRatio D w a = w (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) := by
    unfold maxWronskianRatio; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := hZImpl
  have hCardBound_12 : maxWronskianRatio D w (resultantIffRoots s a) = maxWronskianRatio D w a ∧ eighthPowerGapRatio w (resultantIffRoots s a) = eighthPowerGapRatio w a ∧
      pairedWronskianRatio D w (resultantIffRoots s a) = pairedWronskianRatio D w a ∧ firstPairValuationRatio w (resultantIffRoots s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨unfoldLeAntisymmEq_2 _ _, unfoldEqInProof_12 _ heq, nonnegativeIdentity_5 _ _, ?_⟩
      have hR' : ToMultisetCondition D w δ (existsFrameFlat a) := hR
      unfold ToMultisetCondition at hR'
      rw [ite_eq_right (by rw [detFinThree_17]; exact lt_irrefl _), aIdentity_28] at hR'
      show firstPairValuationRatio w (existsFrameFlat a) = _
      rw [detFinThree_17, ← hem, hR'.1]
  obtain ⟨hs1, hs2Impl, hEquivIdentity, hSBound_4⟩ := hCardBound_12
  unfold maxNonnegative_3 at hz
  have hpos : weightedWronskianRatio D w (resultantIffRoots s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have hNonnegativeEqBy_2 : (pairedWronskianRatio D w a * maxWronskianRatio D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← hEquivIdentity]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (mapMulMulLeOfLeOneLeftLe_2 hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, hmlt⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (eighthPowerDifference a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (eighthPowerDifference a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (hNeInProof 0) (hNeInProof 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨eighthPowerDifference a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (hNeInProof 2)), (max_eq_left h).symm, hlt⟩
  have hExpIdentity_7 : weightedWronskianRatio D w (resultantIffRoots s a) = w ((coordinateWronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (eighthPowerDifference a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold weightedWronskianRatio; rw [hs1, hs2Impl, hSBound_4, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hg : eighthPowerDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNeInProof 3))
  have hE2Impl := powBoundInProof_1514 hap hw hg hh
  have hE1 := mulEqOne_8 hap hh
  rw [subEqEquivPerm δ heq hNeInProof hbe]
  set E2 := δ (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (eighthPowerDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (eighthPowerDifference a / a 3 ^ 8) / (eighthPowerDifference a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with circleMapInProof_9
  set E1Impl := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with supportFilter_11
  have f1 : w (coordinateWronskian D a 3 1 / coordinateWronskian D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have f3Impl : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have f4 : w (a 0 / a 1) = 1 := by rw [map_div₀, h01Impl, div_self (hwa 1)]
  have pairIdentity_2 : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := hNeInProof
  have h0 := hNeInProof 0; have h1 := hNeInProof 1; have h2 := hNeInProof 2; have h3 := hNeInProof 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (eighthPowerDifference a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (eighthPowerDifference a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((coordinateWronskian D a 3 1 / coordinateWronskian D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hw2Impl)).mpr hE2Impl
    have f5 : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr hmlt
    have hr : w ((coordinateWronskian D a 3 1 / coordinateWronskian D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, f3Impl, f4, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le f1)).trans
        (pow_le_one₀ zero_le f2))) f5
    have hP : 0 < w ((coordinateWronskian D a q.1 q.2 / a 2 ^ 2) ^ 4 * (eighthPowerDifference a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hq0Impl (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (eighthPowerDifference a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (hExpIdentity_7 ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * E1Impl * a 0 ^ 7 * coordinateWronskian D a 0 1 * coordinateWronskian D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        coordinateWronskian D a 0 1 / a 2 ^ 2 * (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) *
        ((coordinateWronskian D a 3 1 / coordinateWronskian D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * E1Impl)) := by
      field_simp
    have g1 : w (-4 * E1Impl) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (hE1.trans_lt hw)
    have hr : w ((coordinateWronskian D a 3 1 / coordinateWronskian D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * E1Impl)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, f3Impl, f4, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((mul_le_of_le_one_left zero_le f1).trans pairIdentity_2)) g1
    have hp0 : 0 < w (coordinateWronskian D a 0 1 / a 2 ^ 2) * w (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (coordinateWronskian D a 0 1 / a 2 ^ 2) ≤ pairedWronskianRatio D w a := by
      unfold pairedWronskianRatio
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hNonnegativeIdentity_3 : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hNonnegativeEqBy_2
    rw [key, map_mul, map_mul]
    calc w (coordinateWronskian D a 0 1 / a 2 ^ 2) * w (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) * _
        < w (coordinateWronskian D a 0 1 / a 2 ^ 2) * w (coordinateWronskian D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ pairedWronskianRatio D w a * maxWronskianRatio D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := hNonnegativeIdentity_3

theorem subLeMax_7 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (aevalElim_16 : SubMatrixRelEqCases D a) (hZImpl : MaxNonnegativeFullCondition D w δ a X)
    (hb : eighthPowerGapRatio w a ≠ smallerPairValuationRatio w a ^ 8) : w (equivPermLam_2 D δ (existsFrameFlat a) - equivPermLam_2 D δ a) < X := by
  have h01Impl := valuationMapNegEq_6 (w := w) aevalElim_16.eq hb
  have hPowEqCastNonneg_4 : (existsFrameFlat a) 0 ^ 8 + (existsFrameFlat a) 3 ^ 8 = (existsFrameFlat a) 1 ^ 8 + (existsFrameFlat a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -aevalElim_16.eq
  have h23 : w (a 2) = w (a 3) :=
    valuationMapNegEq_6 (w := w) (a := existsFrameFlat a) hPowEqCastNonneg_4 (by rw [unfoldEqInProof_12 w aevalElim_16.eq, minMaxEq]; exact hb)
  have hbe : eighthPowerDifference a ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact subLtX hw hap aevalElim_16.eq aevalElim_16.ne hbe (aevalElim_16.atTopAlgebraMap 0 1 (by decide)) hZImpl h01Impl h23 hle hb
  · have := subLtX (a := existsFrameFlat a) hw hap hPowEqCastNonneg_4 (fun i => by fin_cases i <;> exact aevalElim_16.ne _)
      (by rw [equivPermIdentity_5 aevalElim_16.eq]; exact hbe) (aevalElim_16.atTopAlgebraMap 2 3 (by decide)) (notNotInProof_3 hZImpl) h23 h01Impl
      hle (by rw [unfoldEqInProof_12 w aevalElim_16.eq, minMaxEq]; exact hb)
    rwa [aIdentity_28, Valuation.map_sub_swap] at this

theorem fullInProof_7 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (h : FullImpl D w δ a X) : FullImpl D w δ (existsFrameFlat a) X := by
  obtain ⟨hZImpl, aMemB⟩ := h
  refine ⟨notNotInProof_3 hZImpl, ?_⟩
  rw [unfoldEqInProof_12 w aevalElim_16.eq, minMaxEq]
  by_cases hb : eighthPowerGapRatio w a = smallerPairValuationRatio w a ^ 8
  · exact Or.inl hb
  right
  rcases aMemB with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact subLeMax_7 hw hap aevalElim_16 hZImpl hb

end charZeroCharZeroOfInjectiveAlgebra_28

theorem charZeroCharZeroOfInjectiveAlgebra_28 : AddSubgroupSubmoduleCondition := by
  intro K F _ _ _ _ _ D S a z X _ aevalElim_16 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨hX, subgroupZMod_3, h0, hd⟩ := hF
  exact ⟨⟨hX, subgroupZMod_3, charZeroCharZeroOfInjectiveAlgebra_28.fullInProof_7 h2 S.subgroupEquivIdentity aevalElim_16 h0,
    fun d => charZeroCharZeroOfInjectiveAlgebra_28.fullInProof_7 (charZeroCharZeroOfInjectiveAlgebra_28.oneStrictBound_106 S h2 d) (S.ap d) aevalElim_16 (hd d)⟩,
    charZeroCharZeroOfInjectiveAlgebra_28.lamAlgebraMap hS⟩

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.MaxDepthApplyRules -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace subalgebraElim_2

theorem primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem primrecSuccEqOfLex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [primrecSucc]

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex]; simp

theorem primrecSuccIdentity (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_4 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [primrecSuccEqZero]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem mulEqInter_2 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity _ _ h1 h2]; omega

theorem unfoldMapMul_2 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity _ _ h1 h2]; omega

theorem primrecSuccNonneg_70 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : primrecSucc y = 0) : 0 ≤ primrecSucc (x / y) := by
  rw [div_eq_mul_inv]; exact mulEqInter_2 hx (by rw [primrecSuccIdentity_4, hy]; simp)

theorem divEqMulInvSucc {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact unfoldMapMul_2 hx (by rw [primrecSuccIdentity_4, hy]; simp)

theorem primrecSuccNonneg {x : Γ} (hx : 0 ≤ primrecSucc x) (n : ℕ) : 0 ≤ primrecSucc (x ^ n) := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact mulEqInter_2 ih hx

theorem succPowSucc_15 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact unfoldMapMul_2 ih hx

theorem primrecSuccNonneg_10 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem maxInProof_69 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccNonneg_15 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ primrecSucc (f i)) :
    0 ≤ primrecSucc (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ primrecSucc γ) (by show 0 ≤ primrecSucc 0; rw [primrecSuccEqZero])
    (fun _ h1 _ h2 => primrecSuccNonneg_10 h1 h2) (fun i _ => h i)

theorem supInProof_3 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => primrecSucc γ = 0) (by show primrecSucc 0 = 0; rw [primrecSuccEqZero])
    (fun _ h1 _ h2 => maxInProof_69 h1 h2) (fun i _ => h i)

theorem primrecSuccNonneg_56 {x : Γ} (h : primrecSucc x = 0) : 0 ≤ primrecSucc x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem mulMemMulInv {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem invInv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem divEqMulInvInvInv {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact mulMemMulInv hx (invInv hy)

theorem powMemInvPow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem smulNegNegZero {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem algebraMapInProof_97 (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem algebraMapMemMapOfNat : U R (2 : F) := by
  have := algebraMapInProof_97 (R := R) (2 : K); rwa [map_ofNat] at this

theorem rMembership_16 : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem rMembership_13 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem xMemR_3 {x : F} (hx : U R x) : x ∈ R := hx.1

theorem univMembership (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem inrIdentity_6 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : coordinateWronskian D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem divEqMulInvMulMemMem {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : scaledDifferentialMinor D δ b k ∈ R := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  refine mul_mem rMembership_16 (univMembership _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem rMembership_23 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) : equivPermLam_2 D δ b ∈ R := by
  unfold equivPermLam_2 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, rMembership_13, inrIdentity_6, hD, hδ, xMemR_3, mulMemMulInv, divEqMulInvInvInv, powMemInvPow, algebraMapMemMapOfNat]

theorem equivPermMemR_2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : equivPerm_6 D δ b ∈ R := by
  unfold equivPerm_6
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaledDifferentialMinor D δ b k ∈ R := divEqMulInvMulMemMem D δ hD hδ hm
  have hplImpl : ∀ i j, coordinateWronskian D b i j ∈ R := inrIdentity_6 D hD hm
  apply_rules (maxDepth := 400) [hmi, hplImpl, mul_mem, add_mem, pow_mem, rMembership_13, powMemInvPow]

theorem equivPermMemR {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : equivPerm_8 D δ b ∈ R := by
  unfold equivPerm_8 eighthPowerDifference
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaledDifferentialMinor D δ b k ∈ R := divEqMulInvMulMemMem D δ hD hδ hm
  have hplImpl : ∀ i j, coordinateWronskian D b i j ∈ R := inrIdentity_6 D hD hm
  apply_rules (maxDepth := 400) [hmi, hplImpl, mul_mem, add_mem, sub_mem, pow_mem, rMembership_13, powMemInvPow]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))

theorem algebraMapMapOfNat : U R (4 : F) := by
  have := algebraMapInProof_97 (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem primrecSuccEqZero_25 {g : F} (hg : U R g) : primrecSucc (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, primrecSuccIdentity_4] at h2
  omega

theorem primrecSuccEqZero_84 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : primrecSucc (maxCoordinateValuation w b) = 0 :=
  supInProof_3 _ _ fun i => primrecSuccEqZero_25 w hw (hb i)

theorem primrecSuccEqZero_58 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : primrecSucc (firstPairValuationRatio w b) = 0 :=
  divEqMulInvSucc (maxInProof_69 (primrecSuccEqZero_25 w hw (hb 0)) (primrecSuccEqZero_25 w hw (hb 1))) (primrecSuccEqZero_84 w hw hb)

theorem primrecSuccEqZero_171 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) : primrecSucc (eighthPowerGapRatio w b) = 0 :=
  divEqMulInvSucc (primrecSuccEqZero_25 w hw hbe) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 8)

include hD

theorem primrecSuccNonneg_47 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxWronskianRatio D w b) :=
  primrecSuccNonneg_70 (primrecSuccNonneg_15 _ _ fun _ => hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

theorem primrecSuccNonneg_45 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (pairedWronskianRatio D w b) :=
  primrecSuccNonneg_70 (primrecSuccNonneg_10 (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _))
    (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _))) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

theorem primrecSuccNonneg_42 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (firstWronskianRatio D w b) :=
  primrecSuccNonneg_70 (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

include hδ

theorem primrecSuccNonneg_68 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ primrecSucc (scaledMinorValuationRatio D w δ b k) :=
  primrecSuccNonneg_70 (hw _ (divEqMulInvMulMemMem D δ hD hδ (fun i => (hb i).1) k)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 3)

theorem primrecSuccNonneg_39 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxScaledMinorRatio D w δ b) :=
  primrecSuccNonneg_15 _ _ fun k => primrecSuccNonneg_68 D δ w hD hδ hw hb k

theorem primrecSuccNonneg_44 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) :
    0 ≤ primrecSucc (maxNonnegative_3 D w δ b) := by
  unfold maxNonnegative_3 weightedWronskianRatio
  have hn := primrecSuccNonneg_45 D w hD hw hb
  have he := primrecSuccNonneg_47 D w hD hw hb
  have hm := primrecSuccEqZero_58 w hw hb
  have hnb := primrecSuccEqZero_171 w hw hb hbe
  refine primrecSuccNonneg_10 (primrecSuccNonneg_10 (primrecSuccNonneg (mulEqInter_2 hn he) 2) (primrecSuccNonneg_70 (mulEqInter_2 (primrecSuccNonneg he 4) (primrecSuccNonneg (primrecSuccNonneg_56 hnb) 2))
    (unfoldMapMul_2 (succPowSucc_15 hm 4) (maxInProof_69 hnb (unfoldMapMul_2 (primrecSuccEqZero_25 w hw algebraMapMapOfNat) (succPowSucc_15 hm 8)))))) ?_
  split_ifs
  · exact primrecSuccNonneg (hw _ (rMembership_23 D δ hD hδ hb hbe)) 2
  · rw [primrecSuccEqZero]

theorem primrecSuccNonneg_23 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (derivativeInProof_2 D w δ b) := by
  unfold derivativeInProof_2
  refine mulEqInter_2 (primrecSuccNonneg_56 (primrecSuccEqZero_84 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (equivPermMemR_2 D δ hD hδ hb)
  · exact hw _ (equivPermMemR D δ hD hδ hb)
  · exact hw _ (equivPermMemR D δ hD hδ hb')

omit hD hδ hw in
theorem finCasesInProof_11 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (equivPermLam k b i) := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat] <;> exact hb _

theorem primrecSuccNonneg_35 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (univSup_4 D w δ b) :=
  primrecSuccNonneg_15 _ _ fun k => primrecSuccNonneg_23 D δ w hD hδ hw (finCasesInProof_11 hb k)

theorem primrecSuccNonneg_61 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxNonnegativeNonnegative D w δ b) := by
  unfold maxNonnegativeNonnegative
  split_ifs
  · exact mulEqInter_2 (primrecSuccNonneg_45 D w hD hw hb) (primrecSuccNonneg_47 D w hD hw hb)
  · exact primrecSuccNonneg_35 D δ w hD hδ hw hb

end val

section valuationConditionIff
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem finCasesInProof_8 {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (subMemSubmodule a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] <;>
    first | exact ha _ | exact mulMemMulInv hζ (ha _)

theorem equivPerm_45 (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ algebraMapIdentity D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (eighthPowerDifference (subMemSubmodule a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, eighthPowerDifference, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end valuationConditionIff

end subalgebraElim_2

theorem subalgebraElim_2 : ForAllDataValuationIdentityCondition := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB transcendentalAlgebraMap_9
  obtain ⟨R, hAlgebraMapMemO, hR⟩ := transcendentalAlgebraMap_9
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ primrecSucc (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ algebraMapIdentity D a, subalgebraElim_2.U R g := fun g hg => hAlgebraMapMemO g (hB hg)
  have ha : ∀ i, subalgebraElim_2.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : subalgebraElim_2.U R (algebraMap K F z) := subalgebraElim_2.algebraMapInProof_97 z
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := subalgebraElim_2.finCasesInProof_8 ha hζ
  have hcb := subalgebraElim_2.equivPerm_45 D hA hAlgebraMapEqMapPow_3
  refine ⟨?_, ?_, fun g hg => subalgebraElim_2.primrecSuccEqZero_25 (S.w d) hw (hA g hg)⟩
  · unfold xi2
    split_ifs with h1 h2
    · exact subalgebraElim_2.primrecSuccNonneg_44 D _ _ hD hδ hw (hc _) (hcb _)
    · exact subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_10
        (subalgebraElim_2.mulEqInter_2 (subalgebraElim_2.primrecSuccNonneg_42 D _ hD hw (hc _))
          (subalgebraElim_2.primrecSuccNonneg_47 D _ hD hw ha))
        (subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_68 D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_10 (subalgebraElim_2.primrecSuccNonneg_47 D _ hD hw ha)
        (subalgebraElim_2.primrecSuccNonneg_39 D _ _ hD hδ hw ha)) 4
  · unfold padicIntIffValuation
    split_ifs with h1 h2
    · exact subalgebraElim_2.primrecSuccNonneg_61 D _ _ hD hδ hw (hc _)
    · exact subalgebraElim_2.primrecSuccNonneg_35 D _ _ hD hδ hw (hc _)
    · exact subalgebraElim_2.primrecSuccNonneg_35 D _ _ hD hδ hw ha

end Arithmetic.FourTermEighthPowers
end
end
