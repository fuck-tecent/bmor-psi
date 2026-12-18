import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.MulLtMulIffOfPosLeftDir -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace haveIComapIdentity

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, logLeNatAbs, primrecSucc, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem multiplicativeEqR (r : ℝ) (n : ℤ) : logLeNatAbs (mk r n) = r := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) : primrecSucc (mk r n) = -n := by
  simp [primrecSucc, mk]

theorem iffWithZeroCoeLeCoe {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem toLexIff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem iIdentity_13 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem valueEqZero_810 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normLtOne_7 (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hx)
  have e2 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hy)
  rw [S.hPrimrecSuccEqZero] at e1 e2
  rw [e1, e2, toLexIff] at h
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have e4 := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at e3Impl e4
  rw [e3Impl, e4, toLexIff]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem primrecSuccNonneg_32 (S : DualNumberInProof 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.finsuppStrictBound g) : 0 ≤ primrecSucc (S.w d g) := by
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg)
  rw [S.hPrimrecSuccEqZero] at e1
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at e3Impl
  rw [e3Impl, e1, iffWithZeroCoeLeCoe] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem derivEqFderiv (S : DualNumberInProof 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : primrecSucc (S.w d g) = 0) :
    S.w d g = S.finsuppStrictBound g := by
  have e1 := multiplicativeIdentity ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg)
  rw [S.hPrimrecSuccEqZero] at e1
  have e3Impl := multiplicativeIdentity ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at e3Impl
  rw [e3Impl, h]
  exact e1.symm

def matrixEqOne_4 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def prodEqMul (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def evalEqSuccAbove (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)

def mulMemToSubmodule (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := coordinateWronskian D a i j / (a i * a j)

theorem maxIdentity_3 (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w a = max (matrixEqOne_4 w a) (prodEqMul w a) := by
  unfold maxCoordinateValuation matrixEqOne_4 prodEqMul
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem matrixIdentity_550 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    inlIdentityInr D w a = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
  have h1 : matrixEqOne_4 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : prodEqMul w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (matrixEqOne_4 w a) (prodEqMul w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (matrixEqOne_4 w a) (prodEqMul w a) ≠ 0 := by
    rcases min_choice (matrixEqOne_4 w a) (prodEqMul w a) with e | e <;> rw [e] <;> assumption
  show evalEqSuccAbove D w a / maxCoordinateValuation w a ^ 2 / (min (matrixEqOne_4 w a) (prodEqMul w a) / maxCoordinateValuation w a) = _
  rw [maxIdentity_3, ← max_mul_min (matrixEqOne_4 w a) (prodEqMul w a)]
  field_simp

theorem valuePos_203 (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) : 0 < evalEqSuccAbove D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem leSupMemUnivLe_12 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a i j) ≤ evalEqSuccAbove D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem valueEqZero_588 (a : Fin 4 → F) (i : Fin 4) : coordinateWronskian D a i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem mulLtMulIffOfPosLeftEq (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  simp only [coordinateWronskian]; ring

theorem inlInProof_3 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * coordinateWronskian D a i j = a i * coordinateWronskian D a k j - a j * coordinateWronskian D a k i := by
  simp only [coordinateWronskian]; ring

theorem subIdentity_231 (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    mulMemToSubmodule D a k l - mulMemToSubmodule D a i j = mulMemToSubmodule D a j l - mulMemToSubmodule D a i k := by
  unfold mulMemToSubmodule coordinateWronskian
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem powIdentity_599 [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powEqMul_8 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  unfold eighthPowerDifference coordinateWronskian
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem powEqEquivPerm {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * coordinateWronskian D b 2 3 - b 1 ^ 7 * b 2 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 0 2 := by
  unfold eighthPowerDifference coordinateWronskian
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem powIffMul_3 {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem leMaxLeftLeMaxRightEq_4 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have hxNImpl : w x = N := e ▸ hmax
    refine ⟨hxNImpl, ?_⟩
    by_contra hNeInProof
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hxNImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, hxNImpl] at h
    exact lt_irrefl _ h
  · have minpolyInProof_4 : w y = N := e ▸ hmax
    refine ⟨?_, minpolyInProof_4⟩
    by_contra hNeInProof
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, minpolyInProof_4] at h
    exact lt_irrefl _ h

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
  rw [maxIdentity_3, maxIdentity_3, max_comm]
  rfl

omit [Field F] in
theorem equivIdentity_13 (a : Fin 4 → F) : existsFrameFlat a = fun i => a (i + 2) := by
  funext i
  rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> rfl

theorem unfoldEquivIdentityEq (w : Valuation F Γ) (a : Fin 4 → F) : evalEqSuccAbove D w (existsFrameFlat a) = evalEqSuccAbove D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold evalEqSuccAbove
  rw [equivIdentity_13]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : coordinateWronskian D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = coordinateWronskian D a q.1 q.2 := by
      simp only [coordinateWronskian, e]
    rw [h2] at this
    exact this

theorem mulMemOfReal [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hNeInProof : ∀ i, b i ≠ 0) (hT : 0 < evalEqSuccAbove D w b)
    (hR : ToMultisetCondition D w δ b) :
    prodEqMul w b * w (coordinateWronskian D b 0 1) < matrixEqOne_4 w b * evalEqSuccAbove D w b ∧ matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) < prodEqMul w b * evalEqSuccAbove D w b ∧
    w (coordinateWronskian D b 0 1) < evalEqSuccAbove D w b ∧ w (coordinateWronskian D b 2 3) < evalEqSuccAbove D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (hNeInProof i)
  have hm1 : 0 < matrixEqOne_4 w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : maxCoordinateValuation w b = max (matrixEqOne_4 w b) (prodEqMul w b) := maxIdentity_3 w b
  have hN : 0 < maxCoordinateValuation w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have hZModIdentity_20 : matrixEqOne_4 w b ≤ maxCoordinateValuation w b := hNe ▸ le_max_left _ _
  have hLeMaxRightIdentity_34 : prodEqMul w b ≤ maxCoordinateValuation w b := hNe ▸ le_max_right _ _
  unfold ToMultisetCondition at hR
  split_ifs at hR with hem
  · have symbolInProof_4 : matrixEqOne_4 w b < maxCoordinateValuation w b := by
      have h := hem
      unfold firstPairValuationRatio at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) < matrixEqOne_4 w b * evalEqSuccAbove D w b := by
      have h := hR.1
      unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at h
      exact (powIffMul_3 hN).mp h
    have hm2Impl : prodEqMul w b = maxCoordinateValuation w b := by
      rcases lt_max_iff.mp (hNe ▸ symbolInProof_4) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have colIdentityMemValuationSubring : w (coordinateWronskian D b 0 1) < evalEqSuccAbove D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' hZModIdentity_20 le_rfl))
    have hbe : w (eighthPowerDifference b) ≤ matrixEqOne_4 w b ^ 8 := by
      unfold eighthPowerDifference
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have hMaxEqPowLePowLeft : matrixEqOne_4 w b ^ 8 < maxCoordinateValuation w b ^ 8 := pow_lt_pow_left₀ symbolInProof_4 zero_le (by norm_num)
    have valuationInProof_93 := leMaxLeftLeMaxRightEq_4 w (x := b 2) (y := b 3) (N := maxCoordinateValuation w b) hm2Impl (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = eighthPowerDifference b by unfold eighthPowerDifference; linear_combination -he]
      exact hbe.trans_lt hMaxEqPowLePowLeft)
    have hD := powIdentity_599 (D := D) he
    have hB : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) ≤ matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b := by
      have hsmImpl : matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) < matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b := by
        rw [show matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b = matrixEqOne_4 w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = matrixEqOne_4 w b := (max_eq_right hk).symm
        have e := powEqMul_8 he hD
        have hvImpl := w.map_add (b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1) (eighthPowerDifference b * coordinateWronskian D b 1 3)
        rw [← eq_add_of_sub_eq' e] at hvImpl
        simp only [map_mul, map_pow, valuationInProof_93.1, valuationInProof_93.2, hx1] at hvImpl
        rw [show maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) =
          maxCoordinateValuation w b ^ 7 * matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine hvImpl.trans (max_le ?_ ?_)
        · refine le_trans ?_ hsmImpl.le
          rw [show matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) =
            matrixEqOne_4 w b ^ 7 * maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (leSupMemUnivLe_12 w b 1 3)
      · have hx0 : w (b 0) = matrixEqOne_4 w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := powEqEquivPerm he hD
        have hvImpl := w.map_add (b 1 ^ 7 * b 2 * coordinateWronskian D b 0 1) (eighthPowerDifference b * coordinateWronskian D b 0 2)
        rw [← eq_add_of_sub_eq' e] at hvImpl
        simp only [map_mul, map_pow, valuationInProof_93.1, valuationInProof_93.2, hx0] at hvImpl
        rw [show maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) =
          maxCoordinateValuation w b ^ 7 * matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) from (mul_assoc _ _ _).symm]
        refine hvImpl.trans (max_le ?_ ?_)
        · refine le_trans ?_ hsmImpl.le
          rw [show matrixEqOne_4 w b ^ 7 * (maxCoordinateValuation w b * w (coordinateWronskian D b 0 1)) =
            matrixEqOne_4 w b ^ 7 * maxCoordinateValuation w b * w (coordinateWronskian D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (leSupMemUnivLe_12 w b 0 2)
    have extInProof_21 : 0 < maxCoordinateValuation w b ^ 7 := pow_pos hN 7
    have hPowEqPowLtPowLeft : matrixEqOne_4 w b ^ 7 < maxCoordinateValuation w b ^ 7 := pow_lt_pow_left₀ symbolInProof_4 zero_le (by norm_num)
    have BinaryPolynomialImpl : w (coordinateWronskian D b 2 3) < evalEqSuccAbove D w b := by
      have h2 : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) < maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) := by
        refine hB.trans_lt ?_
        rw [show matrixEqOne_4 w b ^ 8 * evalEqSuccAbove D w b = matrixEqOne_4 w b ^ 7 * (matrixEqOne_4 w b * evalEqSuccAbove D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right hPowEqPowLtPowLeft (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left extInProof_21).mp h2)
    have A2 : matrixEqOne_4 w b * w (coordinateWronskian D b 2 3) < prodEqMul w b * evalEqSuccAbove D w b := by
      rw [hm2Impl]
      have h2 : maxCoordinateValuation w b ^ 7 * (matrixEqOne_4 w b * w (coordinateWronskian D b 2 3)) < maxCoordinateValuation w b ^ 7 * (maxCoordinateValuation w b * evalEqSuccAbove D w b) := by
        refine hB.trans_lt ?_
        rw [show maxCoordinateValuation w b ^ 7 * (maxCoordinateValuation w b * evalEqSuccAbove D w b) = maxCoordinateValuation w b ^ 8 * evalEqSuccAbove D w b by
          rw [pow_succ (maxCoordinateValuation w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right hMaxEqPowLePowLeft hT
      exact (mul_lt_mul_iff_of_pos_left extInProof_21).mp h2
    exact ⟨by rw [hm2Impl]; exact h1, A2, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩
  · have hMulLtMulIffOfPosLeft : matrixEqOne_4 w b = maxCoordinateValuation w b := by
      refine le_antisymm hZModIdentity_20 ?_
      have h := not_lt.mp hem
      unfold firstPairValuationRatio at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have hMulLtMulIffOfPosLeft_2 : prodEqMul w b = maxCoordinateValuation w b := by
      have h := hR.1
      unfold firstPairValuationRatio at h
      rw [unfoldLeAntisymmEq] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) < evalEqSuccAbove D w b := by
      have h := hR.2.2.1
      unfold pairedWronskianRatio maxWronskianRatio at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have colIdentityMemValuationSubring := lt_of_le_of_lt (le_max_left _ _) hnn
    have BinaryPolynomialImpl := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [hMulLtMulIffOfPosLeft, hMulLtMulIffOfPosLeft_2]
    exact ⟨mul_lt_mul_of_pos_left colIdentityMemValuationSubring hN, mul_lt_mul_of_pos_left BinaryPolynomialImpl hN, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩

theorem maxNonnegative_2 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (s : Bool) (hR : ToMultisetCondition D w δ (resultantIffRoots s a)) :
    prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a ∧ matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a ∧
    w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a ∧ w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a := by
  cases s
  · exact mulMemOfReal w δ hs.eq hs.ne (valuePos_203 w hs) hR
  · have he : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 = existsFrameFlat a 1 ^ 8 + existsFrameFlat a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have hNeInProof : ∀ i, existsFrameFlat a i ≠ 0 := by
      intro i
      rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < evalEqSuccAbove D w (existsFrameFlat a) := by rw [unfoldEquivIdentityEq]; exact valuePos_203 w hs
    have h := mulMemOfReal w δ he hNeInProof hT hR
    rw [unfoldEquivIdentityEq] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem leMaxLeftLeMaxRightLe (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ matrixEqOne_4 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem leMaxLeftLeMaxRightLe_3 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ prodEqMul w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem valuationMapNegEq_7 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [mulLtMulIffOfPosLeftEq a i j, Valuation.map_neg]

theorem ltOfLtOfLeValuationEq (w : Valuation F Γ) {a : Fin 4 → F} (hNeInProof : ∀ i, a i ≠ 0) (_hT : 0 < evalEqSuccAbove D w a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = matrixEqOne_4 w a)
    (hxl : w (a l) = prodEqMul w a) : evalEqSuccAbove D w a = w (coordinateWronskian D a k l) := by
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [valueEqZero_588]
    · exact le_rfl
    · rw [valuationMapNegEq_7 w a 0 1]
    · simp [valueEqZero_588]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [valueEqZero_588]
    · exact le_rfl
    · rw [valuationMapNegEq_7 w a 2 3]
    · simp [valueEqZero_588]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j hi hj
    have s1 : matrixEqOne_4 w a * w (coordinateWronskian D a i j) ≤ matrixEqOne_4 w a * w (coordinateWronskian D a k j) ∨
        matrixEqOne_4 w a * w (coordinateWronskian D a i j) ≤ prodEqMul w a * w (coordinateWronskian D a 0 1) := by
      have hvImpl := w.map_sub (a i * coordinateWronskian D a k j) (a j * coordinateWronskian D a k i)
      rw [← inlInProof_3 a i j k, map_mul, map_mul, map_mul, hxk] at hvImpl
      rcases le_max_iff.mp hvImpl with h | h
      · exact Or.inl (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe_3 w a hj) (hp1 k i hk hi)))
    have s2 : prodEqMul w a * w (coordinateWronskian D a k j) ≤ matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) ∨
        prodEqMul w a * w (coordinateWronskian D a k j) ≤ prodEqMul w a * w (coordinateWronskian D a k l) := by
      have hvImpl := w.map_sub (a k * coordinateWronskian D a l j) (a j * coordinateWronskian D a l k)
      rw [← inlInProof_3 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at hvImpl
      rcases le_max_iff.mp hvImpl with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (leMaxLeftLeMaxRightLe_3 w a hj) ?_))
        rw [valuationMapNegEq_7 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (coordinateWronskian D a k j) < evalEqSuccAbove D w a :=
          (mul_lt_mul_iff_of_pos_left hm2Impl).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (coordinateWronskian D a k j) ≤ w (coordinateWronskian D a k l) := le_of_mul_le_mul_left s2 hm2Impl
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j hj hi
    rw [valuationMapNegEq_7 w a j i]
    exact hc j i hj hi
  have hallImpl : ∀ i j : Fin 4, w (coordinateWronskian D a i j) ≤ w (coordinateWronskian D a k l) ∨ w (coordinateWronskian D a i j) < evalEqSuccAbove D w a := by
    intro i j
    rcases iIdentity_13 i with rfl | rfl | rfl | rfl <;> rcases iIdentity_13 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [valueEqZero_588, map_zero]; exact zero_le)
      | exact Or.inr colIdentityMemValuationSubring
      | exact Or.inr (by rw [valuationMapNegEq_7 w a 0 1]; exact colIdentityMemValuationSubring)
      | exact Or.inr BinaryPolynomialImpl
      | exact Or.inr (by rw [valuationMapNegEq_7 w a 2 3]; exact BinaryPolynomialImpl)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
  have hq' : evalEqSuccAbove D w a = w (coordinateWronskian D a q.1 q.2) := hq
  refine le_antisymm ?_ (leSupMemUnivLe_12 w a k l)
  rcases hallImpl q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem matrixIdentityValuationEq (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = matrixEqOne_4 w a)
    (hxl : w (a l) = prodEqMul w a) : inlIdentityInr D w a = w (mulMemToSubmodule D a k l) := by
  rw [matrixIdentity_550 w a hs.ne, mulMemToSubmodule, Valuation.map_div, map_mul, hxk, hxl,
    ltOfLtOfLeValuationEq w hs.ne (valuePos_203 w hs) A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl k l hk hl hxk hxl]

def kkImpl (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def instNoIndexOfNat (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem unfoldInrEq_2 (w : Valuation F Γ) (a : Fin 4 → F) :
    (kkImpl w a = 0 ∨ kkImpl w a = 1) ∧ w (a (kkImpl w a)) = matrixEqOne_4 w a := by
  unfold kkImpl matrixEqOne_4
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem unfoldInrEq_3 (w : Valuation F Γ) (a : Fin 4 → F) :
    (instNoIndexOfNat w a = 2 ∨ instNoIndexOfNat w a = 3) ∧ w (a (instNoIndexOfNat w a)) = prodEqMul w a := by
  unfold instNoIndexOfNat prodEqMul
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem valueNeZero_544 {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : mulMemToSubmodule D a k l ≠ 0 := by
  have existsDenCast : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.atTopAlgebraMap k l existsDenCast) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem mvPolynomialStrictBound (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (mvPolynomialInProof k1Impl analyticAtInProof : Fin 4) (hk0Impl : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1) (hk1Impl : k1Impl = 0 ∨ k1Impl = 1) (hAlgebraMapNeZero : analyticAtInProof = 2 ∨ analyticAtInProof = 3)
    (hx0 : w (a mvPolynomialInProof) = matrixEqOne_4 w a) (hx1 : w (a k1Impl) = matrixEqOne_4 w a) (hxl : w (a analyticAtInProof) = prodEqMul w a) :
    w (mulMemToSubmodule D a mvPolynomialInProof k1Impl) < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := by
  have hpos : 0 < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := (Valuation.pos_iff w).mpr (valueNeZero_544 hs hk0Impl hAlgebraMapNeZero)
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [← matrixIdentityValuationEq w hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl mvPolynomialInProof analyticAtInProof hk0Impl hAlgebraMapNeZero hx0 hxl, matrixIdentity_550 w a hs.ne]
  have hmainImpl : w (coordinateWronskian D a 0 1) / (matrixEqOne_4 w a * matrixEqOne_4 w a) < evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 hm2Impl)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (coordinateWronskian D a 0 1) * (matrixEqOne_4 w a * prodEqMul w a) = matrixEqOne_4 w a * (prodEqMul w a * w (coordinateWronskian D a 0 1)) := by ac_rfl
      _ < matrixEqOne_4 w a * (matrixEqOne_4 w a * evalEqSuccAbove D w a) := h
      _ = evalEqSuccAbove D w a * (matrixEqOne_4 w a * matrixEqOne_4 w a) := by ac_rfl
  rcases hk0Impl with rfl | rfl <;> rcases hk1Impl with rfl | rfl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hx0, hx1, hr]; exact hmainImpl
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hx0, hx1, hr, valuationMapNegEq_7 w a 0 1]; exact hmainImpl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos

theorem analyticAtLtMvPolynomial (w : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a)
    (A1 : prodEqMul w a * w (coordinateWronskian D a 0 1) < matrixEqOne_4 w a * evalEqSuccAbove D w a)
    (A2 : matrixEqOne_4 w a * w (coordinateWronskian D a 2 3) < prodEqMul w a * evalEqSuccAbove D w a)
    (colIdentityMemValuationSubring : w (coordinateWronskian D a 0 1) < evalEqSuccAbove D w a) (BinaryPolynomialImpl : w (coordinateWronskian D a 2 3) < evalEqSuccAbove D w a)
    (mvPolynomialInProof analyticAtInProof l1 : Fin 4) (hk0Impl : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1) (hAlgebraMapNeZero : analyticAtInProof = 2 ∨ analyticAtInProof = 3) (hl1Impl : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a mvPolynomialInProof) = matrixEqOne_4 w a) (hy0 : w (a analyticAtInProof) = prodEqMul w a) (hy1 : w (a l1) = prodEqMul w a) :
    w (mulMemToSubmodule D a analyticAtInProof l1) < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := by
  have hpos : 0 < w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) := (Valuation.pos_iff w).mpr (valueNeZero_544 hs hk0Impl hAlgebraMapNeZero)
  have hm1 : 0 < matrixEqOne_4 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hm2Impl : 0 < prodEqMul w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mulMemToSubmodule D a mvPolynomialInProof analyticAtInProof) = evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [← matrixIdentityValuationEq w hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl mvPolynomialInProof analyticAtInProof hk0Impl hAlgebraMapNeZero hx0 hy0, matrixIdentity_550 w a hs.ne]
  have hmainImpl : w (coordinateWronskian D a 2 3) / (prodEqMul w a * prodEqMul w a) < evalEqSuccAbove D w a / (matrixEqOne_4 w a * prodEqMul w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm2Impl hm2Impl) (mul_pos hm1 hm2Impl)]
    have h := mul_lt_mul_of_pos_left A2 hm2Impl
    calc w (coordinateWronskian D a 2 3) * (matrixEqOne_4 w a * prodEqMul w a) = prodEqMul w a * (matrixEqOne_4 w a * w (coordinateWronskian D a 2 3)) := by ac_rfl
      _ < prodEqMul w a * (prodEqMul w a * evalEqSuccAbove D w a) := h
      _ = evalEqSuccAbove D w a * (prodEqMul w a * prodEqMul w a) := by ac_rfl
  rcases hAlgebraMapNeZero with rfl | rfl <;> rcases hl1Impl with rfl | rfl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hy0, hy1, hr]; exact hmainImpl
  · rw [mulMemToSubmodule, Valuation.map_div, map_mul, hy0, hy1, hr, valuationMapNegEq_7 w a 2 3]; exact hmainImpl
  · simp only [mulMemToSubmodule, valueEqZero_588, zero_div, map_zero]; exact hpos

end haveIComapIdentity

namespace haveIComapIdentity

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem hkLeAntisymmEq (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.finsuppStrictBound (a (kkImpl (S.w d) a)) = matrixEqOne_4 S.finsuppStrictBound a := by
  obtain ⟨hk, hxk⟩ := unfoldInrEq_2 S.finsuppStrictBound a
  obtain ⟨hk', hPowEqIdeal⟩ := unfoldInrEq_2 (S.w d) a
  refine le_antisymm (leMaxLeftLeMaxRightLe S.finsuppStrictBound a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := normLtOne_7 S hlt d
  rw [hPowEqIdeal] at h
  exact absurd (leMaxLeftLeMaxRightLe (S.w d) a hk) (not_le.mpr h)

theorem hlLeAntisymmEq (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.finsuppStrictBound (a (instNoIndexOfNat (S.w d) a)) = prodEqMul S.finsuppStrictBound a := by
  obtain ⟨hl, hxl⟩ := unfoldInrEq_3 S.finsuppStrictBound a
  obtain ⟨hl', hLogEqBy_50⟩ := unfoldInrEq_3 (S.w d) a
  refine le_antisymm (leMaxLeftLeMaxRightLe_3 S.finsuppStrictBound a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := normLtOne_7 S hlt d
  rw [hLogEqBy_50] at h
  exact absurd (leMaxLeftLeMaxRightLe_3 (S.w d) a hl) (not_le.mpr h)

end haveIComapIdentity

theorem haveIComapIdentity : submoduleInProof_22 ForAllDataFlatCondition := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := haveIComapIdentity.maxNonnegative_2 S.finsuppStrictBound S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := haveIComapIdentity.unfoldInrEq_2 S.finsuppStrictBound a
  obtain ⟨hl, hxl⟩ := haveIComapIdentity.unfoldInrEq_3 S.finsuppStrictBound a
  have hg0 := haveIComapIdentity.valueNeZero_544 hs hk hl
  have hw0 : inlIdentityInr D S.finsuppStrictBound a =
      S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) :=
    haveIComapIdentity.matrixIdentityValuationEq S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ hk hl hxk hxl
  have hkeyImpl : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) ≤
      inlIdentityInr D (S.w d) a := by
    intro d
    obtain ⟨hk', hPowEqIdeal⟩ := haveIComapIdentity.unfoldInrEq_2 (S.w d) a
    obtain ⟨hl', hLogEqBy_50⟩ := haveIComapIdentity.unfoldInrEq_3 (S.w d) a
    have hm1 : 0 < haveIComapIdentity.matrixEqOne_4 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have hm2Impl : 0 < haveIComapIdentity.prodEqMul (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl (S.w d) a) (haveIComapIdentity.instNoIndexOfNat (S.w d) a)) ≤
        inlIdentityInr D (S.w d) a := by
      rw [haveIComapIdentity.matrixIdentity_550 _ _ hs.ne, haveIComapIdentity.mulMemToSubmodule, Valuation.map_div, map_mul, hPowEqIdeal, hLogEqBy_50]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 hm2Impl)).mpr (haveIComapIdentity.leSupMemUnivLe_12 _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [haveIComapIdentity.subIdentity_231 a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact haveIComapIdentity.normLtOne_7 S (haveIComapIdentity.analyticAtLtMvPolynomial S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ _ hk' hl' hl
        (haveIComapIdentity.hkLeAntisymmEq S a d) (haveIComapIdentity.hlLeAntisymmEq S a d) hxl) d
    · exact haveIComapIdentity.normLtOne_7 S (haveIComapIdentity.mvPolynomialStrictBound S.finsuppStrictBound hs A1 A2 colIdentityMemValuationSubring BinaryPolynomialImpl _ _ _ hk' hk hl'
        (haveIComapIdentity.hkLeAntisymmEq S a d) hxk (haveIComapIdentity.hlLeAntisymmEq S a d)) d
  have subgroupZMod_3 : ∀ d, primrecSucc (S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a)
      (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a))) = 0 := by
    have hnn : ∀ d, 0 ≤ primrecSucc (S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a)
        (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a))) :=
      fun d => haveIComapIdentity.primrecSuccNonneg_32 S hg0 d ((hkeyImpl d).trans ((hmax d).trans hw0.le))
    intro d
    exact haveIComapIdentity.valueEqZero_810 _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) =
      S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a (haveIComapIdentity.kkImpl S.finsuppStrictBound a) (haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a)) :=
    fun d => haveIComapIdentity.derivEqFderiv S hg0 d (subgroupZMod_3 d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact hkeyImpl d
  intro h01Impl h23
  have algebraMapIdentity_6 : haveIComapIdentity.kkImpl S.finsuppStrictBound a = 1 := by
    unfold haveIComapIdentity.kkImpl
    rw [ite_eq_left h01Impl.le]
  have el : haveIComapIdentity.instNoIndexOfNat S.finsuppStrictBound a = 3 := by
    unfold haveIComapIdentity.instNoIndexOfNat
    rw [ite_eq_left h23.le]
  rw [algebraMapIdentity_6, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (haveIComapIdentity.mulMemToSubmodule D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have hAlgebraMapNeValuation_2 : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) :=
    fun d => haveIComapIdentity.derivEqFderiv S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self hAlgebraMapNeValuation_2]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have hh1Impl : S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self hAlgebraMapNeValuation_2]
  have hOneBound_45 : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    rw [← hh1Impl]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hh1Impl]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam haveIComapIdentity.mulMemToSubmodule
    rw [haveIComapIdentity.mulLtMulIffOfPosLeftEq a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, hOneBound_45, mul_one]
  calc S.finsuppStrictBound (algebraMap K F c) * S.finsuppStrictBound (haveIComapIdentity.mulMemToSubmodule D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.finsuppStrictBound (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr hAlgebraMapNeValuation_2)
    _ = S.finsuppStrictBound (algebraMap K F c) := mul_one _

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.MulLeOneMapAddLe -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace mulLeOne_8

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem oneBound_134 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact algebraMapEqOne_2 hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem algebraMapIdentity_635 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem powIdentity_1218 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem powIdentity_531 (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem mulEqHasAntidiagonal (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem iooEqMul (hF : PairSpaceCondition D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [mulEqHasAntidiagonal] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have e3Impl : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * e3Impl
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem charZeroInProof_6 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem aLeOne_2 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def existsMatrixTrace (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem algebraMapEqZero_39 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := charZeroInProof_6 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, algebraMapIdentity_635, algebraMapIdentity_635, algebraMapIdentity_635, powIdentity_1218, powIdentity_1218, powIdentity_1218] at h1
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h1

theorem unfoldDivEqDivIffEq [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    existsMatrixTrace D γ x y z = existsMatrixTrace D α y z x := by
  have e1 := algebraMapEqZero_39 D h
  unfold existsMatrixTrace
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem algebraMapEqZero_40 {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem mulEqPow_84 (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    existsMatrixTrace D g (h * x) (h * y) (h * z) = existsMatrixTrace D g x y z / h ^ 5 := by
  unfold existsMatrixTrace
  rw [mulEqHasAntidiagonal, mulEqHasAntidiagonal]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem lamBound_34 {u : Valuation F Γ} (hu : PlaceImpl K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (existsMatrixTrace D g x y 1) ≤ 1 := by
  unfold existsMatrixTrace
  rw [one_pow, mul_one, map_div₀, algebraMapEqOne_2 hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem powBoundInProof_1172 {u : Valuation F Γ} (hu : PlaceImpl K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (existsMatrixTrace D γ x y z * x ^ 5) ≤ 1 ∧ u (existsMatrixTrace D γ x y z * y ^ 5) ≤ 1 ∧
      u (existsMatrixTrace D γ x y z * z ^ 5) ≤ 1 := by
  have hDistLeO : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := aLeOne_2 hDistLeO (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := aLeOne_2 hDistLeO (by rw [← map_mul]; exact hyz)
  have maxWronskianRatio : existsMatrixTrace D γ (z * x') (z * y') z = existsMatrixTrace D γ x' y' 1 / z ^ 5 := by
    rw [← mulEqPow_84 D γ hz, mul_one]
  have hp := lamBound_34 D hu hreg hγ hx1 hy1
  have e5 : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [maxWronskianRatio, e5, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [maxWronskianRatio, e5, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem powBoundInProof_1249 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (existsMatrixTrace D γ x y z * x ^ 5) ≤ 1 ∧ u (existsMatrixTrace D γ x y z * y ^ 5) ≤ 1 ∧
      u (existsMatrixTrace D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := unfoldDivEqDivIffEq D hα hγ hx hz h
  have c2 := unfoldDivEqDivIffEq D hβ hα hy hx (algebraMapEqZero_40 h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact powBoundInProof_1172 D hu hreg hγ hz hxz hyz
    · have := powBoundInProof_1172 D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := powBoundInProof_1172 D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := powBoundInProof_1172 D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem aevalIdentity_8 [CharZero K] (hF : PairSpaceCondition D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := charZeroInProof_6 (K := K) (F := F)
  have key : existsMatrixTrace D γ x y z = 0 := by
    by_contra hNeInProof
    obtain ⟨k1Impl, hk1Impl⟩ := hF.const (existsMatrixTrace D γ x y z * x ^ 5)
      (fun u hu => (powBoundInProof_1249 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨k2Impl, hk2Impl⟩ := hF.const (existsMatrixTrace D γ x y z * y ^ 5)
      (fun u hu => (powBoundInProof_1249 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F k1Impl * y ^ 5 = algebraMap K F k2Impl * x ^ 5 := by
      rw [← hk1Impl, ← hk2Impl]; ring
    have e' := congrArg D e
    rw [algebraMapIdentity_635, algebraMapIdentity_635, powIdentity_531, powIdentity_531] at e'
    have hk : algebraMap K F k1Impl ≠ 0 := by
      rw [← hk1Impl]; exact mul_ne_zero hNeInProof (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F k1Impl * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact hNeInProof (by unfold existsMatrixTrace; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → existsMatrixTrace D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold existsMatrixTrace at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← unfoldDivEqDivIffEq D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem sMemEval [CharZero K] (hF : PairSpaceCondition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (hplImpl : coordinateWronskian D a i j = 0) :
    ∀ p q, coordinateWronskian D a p q = 0 := by
  unfold coordinateWronskian at hplImpl
  obtain ⟨r, hr⟩ := iooEqMul D hF (hc i).2 (sub_eq_zero.1 hplImpl)
  have hNeInProof : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := aevalIdentity_8 D hF hNeInProof (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := aevalIdentity_8 D hF (hc l).1 hNeInProof (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have hallImpl : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, algebraMapIdentity_635]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold coordinateWronskian
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * hallImpl q - a q * hallImpl p
  simpa [(hc i).2] using h5

theorem valueEqZero_1000 [CharZero K] (hF : PairSpaceCondition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (hplImpl : coordinateWronskian D a i j = 0) :
    ∀ p q, coordinateWronskian D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hplImpl hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl

def pderivDivisibility (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def pairEqBase (t : F) : F := t * D t

def pairEqInt (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def instValuationSubringMax (x y z : F) : F :=
  x ^ 2 * (pairEqBase D y * pairEqInt D z - pairEqBase D z * pairEqInt D y) - y ^ 2 * (pairEqBase D x * pairEqInt D z - pairEqBase D z * pairEqInt D x) +
    z ^ 2 * (pairEqBase D x * pairEqInt D y - pairEqBase D y * pairEqInt D x)

theorem powIdentity_1000 (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem algebraMapIdentity_345 (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [algebraMapIdentity_635, powIdentity_1218, map_mul, map_ofNat]; ring

theorem algebraMapIdentity_379 (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [algebraMapIdentity_635, mulEqHasAntidiagonal, powIdentity_1000]

theorem pderivDivisibilityEqAlgebraMap_2 (ofRealIdentity subIffAsIdeal zeroLocusGt : K) (x y z : F) :
    pderivDivisibility D (algebraMap K F ofRealIdentity * x ^ 8) (algebraMap K F subIffAsIdeal * y ^ 8) (algebraMap K F zeroLocusGt * z ^ 8) =
      64 * algebraMap K F (ofRealIdentity * subIffAsIdeal * zeroLocusGt) * (x * y * z) ^ 6 * instValuationSubringMax D x y z := by
  unfold pderivDivisibility instValuationSubringMax pairEqBase pairEqInt
  rw [algebraMapIdentity_345, algebraMapIdentity_345, algebraMapIdentity_345, algebraMapIdentity_379, algebraMapIdentity_379, algebraMapIdentity_379]
  simp only [map_mul, map_ofNat]
  ring

theorem pderivDivisibilityIdentity_10 (x0 x1 x2Impl powBoundInProof_2 : F) (h : x0 + x1 + x2Impl + powBoundInProof_2 = 0) :
    pderivDivisibility D x0 x1 powBoundInProof_2 = -pderivDivisibility D x0 x1 x2Impl ∧ pderivDivisibility D x0 x2Impl powBoundInProof_2 = pderivDivisibility D x0 x1 x2Impl ∧
      pderivDivisibility D x1 x2Impl powBoundInProof_2 = -pderivDivisibility D x0 x1 x2Impl := by
  rw [show powBoundInProof_2 = -(x0 + x1 + x2Impl) by linear_combination h]
  unfold pderivDivisibility
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem mulEqPow_58 (h x y z : F) : instValuationSubringMax D (h * x) (h * y) (h * z) = h ^ 6 * instValuationSubringMax D x y z := by
  unfold instValuationSubringMax pairEqBase pairEqInt
  simp only [mulEqHasAntidiagonal, map_add]
  ring

theorem powIdentity_628 (x y z : F) : instValuationSubringMax D x y z =
    x ^ 2 * (pairEqBase D y * pairEqInt D z) + -(x ^ 2 * (pairEqBase D z * pairEqInt D y)) + -(y ^ 2 * (pairEqBase D x * pairEqInt D z)) +
      y ^ 2 * (pairEqBase D z * pairEqInt D x) + z ^ 2 * (pairEqBase D x * pairEqInt D y) + -(z ^ 2 * (pairEqBase D y * pairEqInt D x)) := by
  unfold instValuationSubringMax; ring

theorem addLeM (u : Valuation F Γ) {M : Γ} (t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u t3Impl ≤ M) (h4 : u univPiFinset ≤ M) (h5 : u ltOfLeOfNeSubAddCancel ≤ M) (h6Impl : u powBoundInProof_10 ≤ M) :
    u (t1 + -t2 + -t3Impl + univPiFinset + ltOfLeOfNeSubAddCancel + -powBoundInProof_10) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u t3Impl, ← Valuation.map_neg u powBoundInProof_10] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) h6Impl

theorem addLtM_3 (u : Valuation F Γ) {M : Γ} (t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u t3Impl < M) (h4 : u univPiFinset < M) (h5 : u ltOfLeOfNeSubAddCancel < M) (h6Impl : u powBoundInProof_10 < M) :
    u (t1 + -t2 + -t3Impl + univPiFinset + ltOfLeOfNeSubAddCancel + -powBoundInProof_10) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u t3Impl, ← Valuation.map_neg u powBoundInProof_10] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) h6Impl

theorem depBound_2 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (pairEqBase D q * pairEqInt D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (pairEqInt D r) ≤ 1 := by
    unfold pairEqInt
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := oneBound_134 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold pairEqBase
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (pairEqInt D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem mBound_49 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (h6Impl : u z * (u y * u (D y)) ≤ M) : u (instValuationSubringMax D x y z) ≤ M := by
  rw [powIdentity_628]
  exact addLeM u _ _ _ _ _ _ ((depBound_2 D hu hreg hx hz).trans h1)
    ((depBound_2 D hu hreg hx hy).trans h2) ((depBound_2 D hu hreg hy hz).trans h3)
    ((depBound_2 D hu hreg hy hx).trans h4) ((depBound_2 D hu hreg hz hy).trans h5)
    ((depBound_2 D hu hreg hz hx).trans h6Impl)

theorem mStrictBound_3 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (h6Impl : u z * (u y * u (D y)) < M) : u (instValuationSubringMax D x y z) < M := by
  rw [powIdentity_628]
  exact addLtM_3 u _ _ _ _ _ _ ((depBound_2 D hu hreg hx hz).trans_lt h1)
    ((depBound_2 D hu hreg hx hy).trans_lt h2) ((depBound_2 D hu hreg hy hz).trans_lt h3)
    ((depBound_2 D hu hreg hy hx).trans_lt h4) ((depBound_2 D hu hreg hz hy).trans_lt h5)
    ((depBound_2 D hu hreg hz hx).trans_lt h6Impl)

theorem mulLtOne_26 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem mulLtOne_9 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact mulLtOne_26 hb ha

theorem pderivDivisibilityIdentity_6 (h x y z : F) : pderivDivisibility D (h * x) (h * y) (h * z) = h ^ 3 * pderivDivisibility D x y z := by
  unfold pderivDivisibility
  simp only [mulEqHasAntidiagonal, map_add]
  ring

theorem mvPolynomialEqZero (hF : PairSpaceCondition D) {x y z : F} (hx : x ≠ 0) (hw : pderivDivisibility D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have eyImpl : y = x * v1 := by simp only [v1]; field_simp
  have ez : z = x * v2 := by simp only [v2]; field_simp
  have hw2Impl : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := pderivDivisibilityIdentity_6 D x 1 v1 v2
    rw [mul_one, ← eyImpl, ← ez, hw] at this
    unfold pderivDivisibility at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [eyImpl, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [mulEqHasAntidiagonal] at e2
      have e3Impl : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + hw2Impl - D (D v1) * e3Impl
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, algebraMapIdentity_635, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [ez, eyImpl, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem pderivDivisibilityEqAlgebraMap (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    pderivDivisibility D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [pderivDivisibilityEqAlgebraMap_2]
  have := mulEqPow_58 D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem existsSumUnivFourPderivDivisibility [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := pderivDivisibilityIdentity_10 D _ _ _ _ hsum
  have hvalImpl : ∀ x y z : Fin 4, (pderivDivisibility D (U c a x) (U c a y) (U c a z) =
      pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) ∨ pderivDivisibility D (U c a x) (U c a y) (U c a z) =
      -pderivDivisibility D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have hMDivisibility : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := oneBound_134 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact algebraMapEqOne_2 hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := pderivDivisibilityEqAlgebraMap D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, hMDivisibility, one_mul]
    · rw [show pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) = -pderivDivisibility D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, hMDivisibility, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, hvalImpl 1 2 3 (Or.inr submoduleExpSym) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, hvalImpl 0 2 3 (Or.inl w2Impl) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, hvalImpl 0 1 3 (Or.inr w1Impl) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, hvalImpl 0 1 2 (Or.inl rfl) (by ring)⟩

theorem gramEqDet : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem valueEqZero_869 [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : coordinateWronskian D a i j = 0 := by
  have := charZeroInProof_6 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [algebraMapIdentity_345, algebraMapIdentity_635, algebraMapIdentity_345] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * coordinateWronskian D a i j = 0 := by
    unfold coordinateWronskian; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem oneBound_485 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  aLeOne_2 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem oneStrictBound_110 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end mulLeOne_8

theorem mulLeOne_8 : FrameGenusCondition := by
  intro K F _ _ _ _ D c a hF hca hsum hoff groupInProof_3
  have hLogEqBy_25 : ∑ i, mulLeOne_8.U c a i = 0 := hsum
  have hAddDistinct_18 : ∀ i j, i ≠ j → mulLeOne_8.U c a i + mulLeOne_8.U c a j ≠ 0 := hoff
  have hplImpl : ∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := groupInProof_3
    exact hpq (mulLeOne_8.valueEqZero_1000 D hF c a hca hAddDistinct_18 hLogEqBy_25 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have hByIdentity_776 : ∀ u, PlaceImpl K u → u (mulLeOne_8.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [hvImpl]
    exact mulLeOne_8.mBound_49 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ hByIdentity_776
  have hG0Impl : mulLeOne_8.G D c a ≠ 0 := by
    intro h0
    have hw : mulLeOne_8.pderivDivisibility D (mulLeOne_8.U c a 0) (mulLeOne_8.U c a 1)
        (mulLeOne_8.U c a 2) = 0 := by
      unfold mulLeOne_8.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have hU0Impl : mulLeOne_8.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases mulLeOne_8.mvPolynomialEqZero D hF hU0Impl hw with ⟨l, hl⟩ | ⟨k, m, injRingHom⟩
    · exact hplImpl 0 1 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at injRingHom
        exact hplImpl 1 2 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 2).1 (hca 2).2 injRingHom)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at injRingHom
        exact hplImpl 0 2 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 2).1 (hca 2).2 injRingHom)
      obtain ⟨t, -⟩ := mulLeOne_8.aevalIdentity_8 D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold mulLeOne_8.U at injRingHom; simp only [map_mul, map_neg]; linear_combination -injRingHom)
      exact hplImpl 0 1 (by decide) (by unfold coordinateWronskian; rw [t, sub_self])
  have hValueNonneg_22 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact hG0Impl hκ
  have hu1 : ∀ u, PlaceImpl K u → u (mulLeOne_8.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact mulLeOne_8.algebraMapEqOne_2 hu hValueNonneg_22
  refine ⟨hplImpl, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : maxCoordinateValuation u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have himImpl : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, h6Impl⟩, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact mulLeOne_8.oneStrictBound_110 (hca m).2 hi.1
      · exact mulLeOne_8.oneStrictBound_110 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact mulLeOne_8.mulLtOne_26 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact mulLeOne_8.mulLtOne_9 (hb p)
          (mulLeOne_8.mulLtOne_26 (hs q hq) (hr _ (hb q)))
    have hlt1 : u (mulLeOne_8.instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases mulLeOne_8.gramEqDet x y z m i j h1 h2 h3 h4 h5 h6Impl hij himImpl hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← hvImpl, hu1 u hu] at hlt1
    exact lt_irrefl _ hlt1
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      mulLeOne_8.mulLtOne_9 (hb p) (mulLeOne_8.mulLtOne_9 (hb q) (hD _ (hb q)))
    have hlt1 := mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← hvImpl, hu1 u hu] at hlt1
    exact lt_irrefl _ hlt1

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.ZetaDifNeg -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace resolveLeft_2

theorem propextEq_3 {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section InjectiveCondition_4
variable {F : Type} [Field F]

theorem univImageInclusion {N M : ℕ} {L : List F} (h : N ≤ M) : univImage N L ⊆ univImage M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem xMemUnivImage_2 {L : List F} {x : F} (hx : x ∈ L) : x ∈ univImage 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem univImageMembership_3 {L : List F} (N : ℕ) : (1 : F) ∈ univImage N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem univImageMembership_7 {N : ℕ} {L : List F} {g : F} (hg : g ∈ univImage N L) : g⁻¹ ∈ univImage N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mulMemUnivImage_3 {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ univImage N L)
    (hh : h ∈ univImage M L) (h0 : g * h ≠ 0) : g * h ∈ univImage (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', heImpl, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have listHeightLog := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := heImpl i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra hNeInProof
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNeInProof])
      have h2 : e' i = 0 := by
        by_contra hNeInProof
        exact listHeightLog i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNeInProof])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end InjectiveCondition_4

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def InlCondition (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ univImage N (rangeEqTop D δ a ζ), f w = w g ∧ f w' = w' g

def MvPolynomialMemEvalIsPrimeData (b : Fin 4 → F) : Prop := ∃ k i, b = equivPermLam k (evalEqZero_3 ζ i a)

variable {D w w' δ a ζ}

theorem valueEqZero_588 (b : Fin 4 → F) (i : Fin 4) : coordinateWronskian D b i i = 0 := by simp [coordinateWronskian]

theorem memAppendMemConsMem_2 (i j : Fin 4) : coordinateWronskian D a i j ∈ rangeEqTop D δ a ζ := by
  simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem memAppendMemConsMem (j : Fin 4) : a j ∈ rangeEqTop D δ a ζ := by
  simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem resolveLeftMem : (2 : F) ∈ rangeEqTop D δ a ζ := by
  simp [rangeEqTop]

theorem equivPermMembership {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) : ∀ x ∈
    ([eighthPowerDifference b, equivPermLam_2 D δ b, equivPerm_6 D δ b, equivPerm_8 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (scaledDifferentialMinor D δ b)), x ∈ rangeEqTop D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold rangeEqTop
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem repEqZero_2 {N : ℕ} (hN : 1 ≤ N) : InlCondition D w w' δ a ζ N fun _ => 0 :=
  ⟨coordinateWronskian D a 0 0, univImageInclusion hN (xMemUnivImage_2 (memAppendMemConsMem_2 0 0)), by simp [valueEqZero_588],
    by simp [valueEqZero_588]⟩

theorem repEqOne (N : ℕ) : InlCondition D w w' δ a ζ N fun _ => 1 :=
  ⟨1, univImageMembership_3 N, by simp, by simp⟩

theorem inlCondition {N M : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) (h : N ≤ M) :
    InlCondition D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, univImageInclusion h hg, h1, h2⟩

theorem inlConditionGt_9 {x : F} (hx : x ∈ rangeEqTop D δ a ζ) : InlCondition D w w' δ a ζ 1 fun v => v x :=
  ⟨x, xMemUnivImage_2 hx, rfl, rfl⟩

theorem repIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hN : 1 ≤ N) : InlCondition D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1', e2'⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, z1Impl, z2Impl⟩ := repEqZero_2 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, e1', ← Valuation.map_mul, h0, Valuation.map_zero]; exact z1Impl
    · show f w' * h w' = w' z
      rw [e2, e2', ← Valuation.map_mul, h0, Valuation.map_zero]; exact z2Impl
  · exact ⟨g * g', mulMemUnivImage_3 hg hg' h0, by simp only [e1, e1', Valuation.map_mul],
      by simp only [e2, e2', Valuation.map_mul]⟩

theorem repIdentity_6 {N : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) :
    InlCondition D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, univImageMembership_7 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem inlConditionGt_14 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hN : 1 ≤ N) : InlCondition D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using repIdentity hf (repIdentity_6 hh) hN

theorem repIdentity_10 {N : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : InlCondition D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := repIdentity ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem inlConditionGt_15 {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) : InlCondition D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, univImageInclusion (le_max_left _ _) hg, by simp only [ite_eq_left h1, e1],
      by simp only [ite_eq_left (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, univImageInclusion (le_max_right _ _) hg, by simp only [ite_eq_right h1, e1],
      by simp only [ite_eq_right (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem oneIdentity_198 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h

theorem valueEqZero_866 [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def mulIdentity_5 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

omit [Field F] in
theorem mulIdentityIdentity_11 (k j : Fin 4) (x : Fin 4 → F) : equivPermLam k x j = x (mulIdentity_5 k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem mulIdentityIdentity_7 (k k' j : Fin 4) : mulIdentity_5 k' (mulIdentity_5 k j) = mulIdentity_5 (mulIdentity_5 k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem mulIdentity_554 (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ evalEqZero_3 ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem mulIdentity_943 [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨valueEqZero_866 hζ, oneIdentity_198 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem mulIdentity_915 {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (k : Fin 4) : MvPolynomialMemEvalIsPrimeData a ζ (equivPermLam k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨mulIdentity_5 k' k, i, funext fun j => by simp only [mulIdentityIdentity_11, mulIdentityIdentity_7]⟩

theorem resolveLeft_4 : MvPolynomialMemEvalIsPrimeData a ζ a := ⟨0, 0, rfl⟩

theorem resolveLeft_5 (q : Fin 3 × Bool) : MvPolynomialMemEvalIsPrimeData a ζ (subMemSubmodule a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem valuationIdentity_129 (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := mulIdentity_554 (a := a) (ζ := ζ) i (mulIdentity_5 k j)
  refine ⟨sf i (mulIdentity_5 k j), fun v => ?_⟩
  rw [mulIdentityIdentity_11, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [oneIdentity_198 hζ v, one_mul]

theorem valuationIdentity_138 [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (coordinateWronskian D b i j) = v (coordinateWronskian D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := mulIdentity_554 (a := a) (ζ := ζ) l (mulIdentity_5 k i)
  obtain ⟨c2, hc2Impl, e2⟩ := mulIdentity_554 (a := a) (ζ := ζ) l (mulIdentity_5 k j)
  refine ⟨sf l (mulIdentity_5 k i), sf l (mulIdentity_5 k j), fun v => ?_⟩
  simp only [coordinateWronskian, mulIdentityIdentity_11, e1, e2]
  exact mulIdentity_943 hζ hc1 hc2Impl _ _ v

end Zeta

section SubringMapsCondition
variable (H : ∀ g ∈ algebraMapIff D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem aevalIdentity_5 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1', e2'⟩ := hh
  rw [e1, e2, e1', e2']
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v hvImpl =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm hvImpl zero_le))
  by_cases h0Impl : g' = 0
  · simp only [h0Impl, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ univImage 200 (rangeEqTop D δ a ζ) :=
    univImageInclusion hNM (mulMemUnivImage_3 hg (univImageMembership_7 hg') (mul_ne_zero h0 (inv_ne_zero h0Impl)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 h0Impl
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 h0Impl
  simp only [← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem iffNotLeAevalIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, aevalIdentity_5 H hh hf (by omega)]

theorem iffLeAntisymmIffAevalIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, aevalIdentity_5 H hf hh hNM, aevalIdentity_5 H hh hf (by omega)]

theorem inlConditionGtMax {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    InlCondition D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := aevalIdentity_5 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, univImageInclusion (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, univImageInclusion (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem inlConditionGtMin {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    InlCondition D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := aevalIdentity_5 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, univImageInclusion (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, univImageInclusion (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem inlConditionGtUniv {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, InlCondition D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    InlCondition D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have hMvPolynomialIdentity_9 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (aevalIdentity_5 H (hf i) (hf i0) hN).1 (hi0Impl i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => hi0Impl i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => hMvPolynomialIdentity_9 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end SubringMapsCondition

section EtaleCoordinates
variable [CharZero F] (H : ∀ g ∈ algebraMapIff D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

omit [CharZero F] in
theorem inlConditionGt_13 : InlCondition D w w' δ a ζ 1 fun v => v 2 := inlConditionGt_9 resolveLeftMem

omit [CharZero F] in
theorem inlConditionGt_6 : InlCondition D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGt_13 (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b)
include H hζ hb

omit [CharZero F] H in
theorem inlConditionGt_7 (j : Fin 4) : InlCondition D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := valuationIdentity_129 hζ hb j
  exact ⟨a j', xMemUnivImage_2 (memAppendMemConsMem j'), hj w, hj w'⟩

omit H in
theorem inlConditionGt_16 (i j : Fin 4) : InlCondition D w w' δ a ζ 1 fun v => v (coordinateWronskian D b i j) := by
  obtain ⟨i', j', hj⟩ := valuationIdentity_138 (D := D) hζ hb i j
  exact ⟨coordinateWronskian D a i' j', xMemUnivImage_2 (memAppendMemConsMem_2 i' j'), hj w, hj w'⟩

omit [CharZero F] in
theorem inlConditionGt_5 : InlCondition D w w' δ a ζ 1 fun v => maxCoordinateValuation v b :=
  inlConditionGtUniv H (fun i v => v (b i)) (fun i => inlConditionGt_7 hζ hb i) (by norm_num)

omit [CharZero F] in
theorem inlConditionGt_12 : InlCondition D w w' δ a ζ 2 fun v => firstPairValuationRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMax H (inlConditionGt_7 hζ hb 0) (inlConditionGt_7 hζ hb 1) (by norm_num))
    (inlConditionGt_5 H hζ hb) (by norm_num)) (by norm_num)

omit [CharZero F] in
theorem inlConditionGt_11 : InlCondition D w w' δ a ζ 9 fun v => eighthPowerGapRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGt_9 (equivPermMembership hb _ (by simp)))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem inlConditionGt_8 : InlCondition D w w' δ a ζ 3 fun v => firstWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGt_16 hζ hb 0 1) (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

omit [CharZero F] in
theorem inlConditionGt_4 (k : Fin 4) : InlCondition D w w' δ a ζ 4 fun v => scaledMinorValuationRatio D v δ b k :=
  inlCondition (inlConditionGt_14 (inlConditionGt_9 (equivPermMembership hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 2) le_rfl) (by norm_num)

omit [CharZero F] in
theorem inlConditionGt_18 : InlCondition D w w' δ a ζ 4 fun v => maxScaledMinorRatio D v δ b :=
  inlConditionGtUniv H (fun k v => scaledMinorValuationRatio D v δ b k) (fun k => inlConditionGt_4 H hζ hb k) (by norm_num)

theorem inlConditionGt_17 : InlCondition D w w' δ a ζ 3 fun v => maxWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtUniv H (fun (q : Fin 4 × Fin 4) v => v (coordinateWronskian D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => inlConditionGt_16 hζ hb q.1 q.2) (by norm_num))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem inlConditionGtNonnegative : InlCondition D w w' δ a ζ 3 fun v => pairedWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMax H (inlConditionGt_16 hζ hb 0 1) (inlConditionGt_16 hζ hb 2 3) (by norm_num))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

omit [CharZero F] in
theorem inlConditionGt_10 : InlCondition D w w' δ a ζ 2 fun v => smallerPairValuationRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMin H
    (inlConditionGtMax H (inlConditionGt_7 hζ hb 0) (inlConditionGt_7 hζ hb 1) (by norm_num))
    (inlConditionGtMax H (inlConditionGt_7 hζ hb 2) (inlConditionGt_7 hζ hb 3) (by norm_num)) (by norm_num))
    (inlConditionGt_5 H hζ hb) (by norm_num)) (by norm_num)

theorem inlConditionGt_20 : InlCondition D w w' δ a ζ 56 fun v => weightedWronskianRatio D v b :=
  inlCondition (inlConditionGt_14
    (repIdentity (repIdentity_10 (inlConditionGt_17 H hζ hb) (by norm_num) 3) (repIdentity_10 (inlConditionGt_11 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (repIdentity (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 3)
      (inlConditionGtMax H (inlConditionGt_11 H hζ hb) (repIdentity inlConditionGt_6 (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem inlConditionGtMaxNonnegative : InlCondition D w w' δ a ζ 56 fun v => maxNonnegative_3 D v δ b :=
  inlCondition (inlConditionGtMax H
    (inlConditionGtMax H (repIdentity_10 (repIdentity (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num)) (by norm_num) 1)
      (inlConditionGt_20 H hζ hb) (by norm_num))
    (inlConditionGt_15 (fun v => eighthPowerGapRatio v b < firstPairValuationRatio v b ^ 8)
      (iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 7) (by norm_num))
      (repIdentity_10 (inlConditionGt_9 (equivPermMembership hb _ (by simp))) le_rfl 1) (repEqZero_2 le_rfl))
    (by norm_num)) (by norm_num)

omit [CharZero F] in
theorem inlConditionGtDerivative : InlCondition D w w' δ a ζ 2 fun v => derivativeInProof_2 D v δ b :=
  inlCondition (repIdentity (inlConditionGt_5 H hζ hb)
    (inlConditionGt_15 (fun v => v (b 0) = maxCoordinateValuation v b)
      (iffLeAntisymmIffAevalIdentity H (inlConditionGt_7 hζ hb 0) (inlConditionGt_5 H hζ hb) (by norm_num))
      (inlConditionGt_9 (equivPermMembership hb _ (by simp)))
      (inlConditionGt_15 (fun v => v (b 2) = maxCoordinateValuation v b)
        (iffLeAntisymmIffAevalIdentity H (inlConditionGt_7 hζ hb 2) (inlConditionGt_5 H hζ hb) (by norm_num))
        (inlConditionGt_9 (equivPermMembership hb _ (by simp))) (inlConditionGt_9 (equivPermMembership hb _ (by simp)))))
    le_rfl) (by norm_num)

omit [CharZero F] in
theorem inlConditionGtUnivSup : InlCondition D w w' δ a ζ 2 fun v => univSup_4 D v δ b :=
  inlConditionGtUniv H (fun k v => derivativeInProof_2 D v δ (equivPermLam k b)) (fun k => inlConditionGtDerivative H hζ (mulIdentity_915 hb k))
    (by norm_num)

theorem inlConditionGt_19 : InlCondition D w w' δ a ζ 6 fun v => maxNonnegativeNonnegative D v δ b :=
  inlCondition (inlConditionGt_15 (fun v => maxNonnegative_3 D v δ b ≤ (v 2 * (firstPairValuationRatio v b * maxWronskianRatio D v b) ^ 2) ^ 2)
    (aevalIdentity_5 H (inlConditionGtMaxNonnegative H hζ hb) (repIdentity_10 (repIdentity inlConditionGt_13 (repIdentity_10 (repIdentity (inlConditionGt_12 H hζ hb)
      (inlConditionGt_17 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (repIdentity (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num)) (inlConditionGtUnivSup H hζ hb)) (by norm_num)

theorem iffMulIdentityUnfold : ToMultisetCondition D w δ b ↔ ToMultisetCondition D w' δ b := by
  have e1 := iffNotLeAevalIdentity H (inlConditionGt_12 H hζ hb) (repEqOne 1) (by norm_num)
  have hac : MvPolynomialMemEvalIsPrimeData a ζ (existsFrameFlat b) := mulIdentity_915 hb 2
  unfold ToMultisetCondition
  by_cases h : firstPairValuationRatio w b < 1
  · have h' : firstPairValuationRatio w' b < 1 := e1.1 h
    rw [ite_eq_left h, ite_eq_left h']
    exact and_congr
      (iffNotLeAevalIdentity H (inlConditionGt_8 H hζ hb) (repIdentity (inlConditionGt_12 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
        (by norm_num))
      (iffNotLeAevalIdentity H (inlConditionGt_4 H hζ hb 2) (repIdentity (inlConditionGt_12 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ firstPairValuationRatio w' b < 1 := fun h' => h (e1.2 h')
    rw [ite_eq_right h, ite_eq_right h']
    exact and_congr (iffLeAntisymmIffAevalIdentity H (inlConditionGt_12 H hζ hac) (repEqOne 1) (by norm_num))
      (and_congr (iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repEqOne 1) (by norm_num))
        (and_congr (iffNotLeAevalIdentity H (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
          (iffNotLeAevalIdentity H (inlConditionGt_18 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))))

omit [CharZero F] in
theorem genIff : CondSuccCondition w b ↔ CondSuccCondition w' b :=
  iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repIdentity inlConditionGt_6 (repIdentity_10 (inlConditionGt_10 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end EtaleCoordinates

end Rep

end resolveLeft_2

open resolveLeft_2

theorem resolveLeft_2 : SubmonoidEndCondition_2 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, MvPolynomialMemEvalIsPrimeData a ζ (subMemSubmodule a ζ q) := resolveLeft_5
  have hR : ∀ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) ↔ ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun q => iffMulIdentityUnfold H hζ (hch q)
  have hE : ∀ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 ↔ firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun q =>
    iffNotLeAevalIdentity H (inlConditionGt_12 H hζ (hch q)) (repEqOne 1) (by norm_num)
  have hxi : InlCondition D w w' δ a ζ 200 fun v => xi2 D v δ a ζ := by
    by_cases h1 : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)
    · have h1Impl : ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h1Impl.choose := propextEq_3 hR h1 h1Impl
      obtain ⟨g, hg, e1, e2⟩ := inlConditionGtMaxNonnegative H hζ (hch h1.choose)
      refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
      · show xi2 D w δ a ζ = w g
        rw [xi2, dite_eq_left h1]; exact e1
      · show xi2 D w' δ a ζ = w' g
        rw [xi2, dite_eq_left h1Impl, ← hc]; exact e2
    · have h1Impl : ¬ ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1
      · have h2' : ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := propextEq_3 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGtMax H
          (repIdentity (inlConditionGt_8 H hζ (hch h2.choose)) (inlConditionGt_17 H hζ resolveLeft_4) (by norm_num))
          (repIdentity_10 (inlConditionGt_4 H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show xi2 D w δ a ζ = w g
          rw [xi2, dite_eq_right h1, dite_eq_left h2]; exact e1
        · show xi2 D w' δ a ζ = w' g
          rw [xi2, dite_eq_right h1Impl, dite_eq_left h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGtMax H (inlConditionGt_17 H hζ resolveLeft_4)
          (inlConditionGt_18 H hζ resolveLeft_4) (by norm_num)) (by norm_num) 3
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show xi2 D w δ a ζ = w g
          rw [xi2, dite_eq_right h1, dite_eq_right h2]; exact e1
        · show xi2 D w' δ a ζ = w' g
          rw [xi2, dite_eq_right h1Impl, dite_eq_right h2']; exact e2
  have residueEqZero_2 : InlCondition D w w' δ a ζ 200 fun v => padicIntIffValuation D v δ a ζ := by
    by_cases h1 : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)
    · have h1Impl : ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h1Impl.choose := propextEq_3 hR h1 h1Impl
      obtain ⟨g, hg, e1, e2⟩ := inlConditionGt_19 H hζ (hch h1.choose)
      refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
      · show padicIntIffValuation D w δ a ζ = w g
        rw [padicIntIffValuation, dite_eq_left h1]; exact e1
      · show padicIntIffValuation D w' δ a ζ = w' g
        rw [padicIntIffValuation, dite_eq_left h1Impl, ← hc]; exact e2
    · have h1Impl : ¬ ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1
      · have h2' : ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := propextEq_3 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := inlConditionGtUnivSup H hζ (hch h2.choose)
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show padicIntIffValuation D w δ a ζ = w g
          rw [padicIntIffValuation, dite_eq_right h1, dite_eq_left h2]; exact e1
        · show padicIntIffValuation D w' δ a ζ = w' g
          rw [padicIntIffValuation, dite_eq_right h1Impl, dite_eq_left h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := inlConditionGtUnivSup H hζ resolveLeft_4
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show padicIntIffValuation D w δ a ζ = w g
          rw [padicIntIffValuation, dite_eq_right h1, dite_eq_right h2]; exact e1
        · show padicIntIffValuation D w' δ a ζ = w' g
          rw [padicIntIffValuation, dite_eq_right h1Impl, dite_eq_right h2']; exact e2
  have hep : InlCondition D w w' δ a ζ 200 fun v => maxWronskianRatio D v a := inlCondition (inlConditionGt_17 H hζ resolveLeft_4) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, genIff H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, residueEqZero_2, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [inlCondition (inlConditionGt_12 H hζ (hch q)) (by norm_num),
      inlCondition (inlConditionGt_10 H hζ (hch q)) (by norm_num),
      inlCondition (inlConditionGtNonnegative H hζ (hch q)) (by norm_num), inlCondition (inlConditionGt_11 H hζ (hch q)) (by norm_num)]

end Arithmetic.FourTermEighthPowers
end
end
