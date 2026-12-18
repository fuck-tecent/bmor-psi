import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD31

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.Submodule -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_516

theorem univBound_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hNpos : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (hc2Impl : w (c 2) = N) (hc3 : w (c 3) = N)
    (h01Impl : w (coordinateWronskian D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    (h23 : w (coordinateWronskian D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤ w (coordinateWronskian D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤ w (coordinateWronskian D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) = Q at h01Impl h23 ⊢
  have hQPos : 0 < Q := lt_of_le_of_lt zero_le h01Impl
  rcases le_or_gt Q (w (coordinateWronskian D c 0 2)) with hAddSubgroupBound | hAddSubgroupBound
  · exact Or.inl hAddSubgroupBound
  rcases le_or_gt Q (w (coordinateWronskian D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := fun i j => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (coordinateWronskian D c i i) < Q := fun i => by
    rw [show coordinateWronskian D c i i = 0 by simp only [coordinateWronskian]; ring, map_zero]; exact hQPos
  have hAddNeZero_2 : w (coordinateWronskian D c 0 3) < Q := by
    have e := congrArg w (mulEqAdd_175 D c)
    rw [map_mul, hc2Impl] at e
    have h : N * w (coordinateWronskian D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (coordinateWronskian D c 2 3) ≤ N * w (coordinateWronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNpos
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left hAddSubgroupBound hNpos
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (coordinateWronskian D c 1 2) < Q := by
    have e := congrArg w (mulIdentity_1402 D c)
    rw [map_mul, hc3] at e
    have h : N * w (coordinateWronskian D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hc2Impl]; exact mul_lt_mul_of_pos_left h13 hNpos
      · rw [map_mul]
        calc w (c 1) * w (coordinateWronskian D c 2 3) ≤ N * w (coordinateWronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNpos
    exact lt_of_mul_lt_mul_left h zero_le
  have hallImpl : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (coordinateWronskian D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rwa [hsym])
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hQPos)).2 hallImpl
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem nonnegativeLtX {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (h8Impl : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : coordinateWronskian D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (hradImpl : ToMultisetCondition D w δ c)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) (integerInProof_16 : maxNonnegativeNonnegative D w δ c ≤ w 2 * X)
    (hscImpl : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) :
    pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
  have hvImpl : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := maxIdentity_203 w c
  have hSymbol_37 := maxIdentityMaxCommEq_5 w c
  have hSubmoduleEqOneLeIffNeZero_2 := maxIdentityMaxCommEq_8 w c
  have hSymbol_44 := maxIdentityMaxCommEq_2 w c
  set N := maxCoordinateValuation w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) with hQ
  set p := w (coordinateWronskian D c 0 1) with hp
  set q := w (coordinateWronskian D c 2 3) with hq
  have hXPos : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have hLeMaxRightIdentity_46 : M' ≤ N := hNe ▸ le_max_right _ _
  have hMPos : 0 < M := lt_of_lt_of_le (hvImpl 0) (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le hMPos hMN
  have hPPos : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 algebraMapInProof_147)
  have hle : ∀ i j, w (coordinateWronskian D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have hQPos : 0 < Q := lt_of_lt_of_le hPPos hpQ
  have hSymbol_57 : firstPairValuationRatio w c = M / N := rfl
  have hPowIdentity_823 : maxWronskianRatio D w c = Q / N ^ 2 := rfl
  have hMulEqPow_14 : firstPairValuationRatio w c * maxWronskianRatio D w c = M * Q / N ^ 3 := by
    rw [hSymbol_57, hPowIdentity_823, div_mul_div_comm, ← pow_succ']
  by_cases hem : firstPairValuationRatio w c < 1
  swap
  · exfalso
    unfold ToMultisetCondition at hradImpl
    simp only [hem, ↓reduceIte] at hradImpl
    obtain ⟨hA, hnb, -, -⟩ := hradImpl
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [hSymbol_57]; exact (div_lt_one₀ hNpos).2 h
    have h2 : M' = N := by
      have e : firstPairValuationRatio w (existsFrameFlat c) = M' / N := by
        unfold firstPairValuationRatio; rw [hSymbol_37]; simp [existsFrameFlat, hM']
      rw [e, div_eq_one_iff_eq hNpos.ne'] at hA
      exact hA
    have hValueIdentity : smallerPairValuationRatio w c = 1 := by
      have e : smallerPairValuationRatio w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self hNpos.ne'
    rw [hValueIdentity, one_pow] at hscImpl
    exact absurd hnb (not_lt.2 hscImpl)
  have hMLtN : M < N := (div_lt_one₀ hNpos).1 (hSymbol_57 ▸ hem)
  have hrad' := hradImpl
  unfold ToMultisetCondition at hrad'
  simp only [hem, ↓reduceIte] at hrad'
  obtain ⟨hpn, hmn⟩ := hrad'
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := hMulEqPow_14 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos hNpos 2) (pow_pos hNpos 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hR2Impl : w (scaledDifferentialMinor D δ c 2) < M * Q := by
    have h : w (scaledDifferentialMinor D δ c 2) / N ^ 3 < M * Q / N ^ 3 := hMulEqPow_14 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos hNpos 3) (pow_pos hNpos 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hMatrixIdentity_57 : M' = N := by
    refine le_antisymm hLeMaxRightIdentity_46 (not_lt.1 fun h => ?_)
    have h3 := max_lt hMLtN h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have hEquivPermEqBy_7 : w (eighthPowerDifference c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hEquivPermEqBy_3 : M ^ 8 ≤ w (eighthPowerDifference c) := by
    have e : smallerPairValuationRatio w c = M / N := by
      have e' : smallerPairValuationRatio w c = min M M' / N := rfl
      rw [e', hMatrixIdentity_57, min_eq_left hMN]
    rw [e, div_pow] at hscImpl
    have h := (div_le_div_iff₀ (pow_pos hNpos 8) (pow_pos hNpos 8)).1 hscImpl
    exact le_of_mul_le_mul_right h (pow_pos hNpos 8)
  have hbeqImpl : w (eighthPowerDifference c) = M ^ 8 := le_antisymm hEquivPermEqBy_7 hEquivPermEqBy_3
  have hEquivPermEqUnfold : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNeInProof
    have hlt : w (eighthPowerDifference c) < N ^ 8 := hbeqImpl ▸ pow_lt_pow_left₀ hMLtN zero_le (by norm_num)
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (eighthPowerDifference c) = w (c 3 ^ 8) := by
        rw [hEquivPermEqUnfold]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMatrixIdentity_57] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (eighthPowerDifference c) = w (c 2 ^ 8) := by
        rw [hEquivPermEqUnfold]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMatrixIdentity_57] at hlt
      exact lt_irrefl _ hlt
  have hc2Impl : w (c 2) = N := by
    rw [← hMatrixIdentity_57, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ hc2Impl
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have hOneBound_37 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hSymbol_55 : firstPairValuationRatio w c ≠ 0 := by
    rw [hSymbol_57]; exact div_ne_zero hMPos.ne' hNpos.ne'
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    have e : eighthPowerGapRatio w c = w (eighthPowerDifference c) / N ^ 8 := rfl
    rw [e, hbeqImpl, hSymbol_57, div_pow]
  have hExpIdentity_7 : weightedWronskianRatio D w c = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by
    unfold weightedWronskianRatio
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : weightedWronskianRatio D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [hExpIdentity_7, hMulEqPow_14] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hNpos 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : pairedWronskianRatio D w c * maxWronskianRatio D w c = max p q * Q / N ^ 4 := by
    have e : pairedWronskianRatio D w c = max p q / N ^ 2 := rfl
    rw [e, hPowIdentity_823, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have finsuppSingle_53 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos hMPos 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with h01Impl | h01Impl
    · have hm : M = w (c 1) := max_eq_right h01Impl
      have e := congrArg w (powEqEquivPerm_7 D c h8Impl heq)
      rw [map_mul, map_mul, map_pow, hc2Impl, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := finsuppSingle_53.le
      · rw [map_mul]; exact mul_le_mul' hEquivPermEqBy_7 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left h01Impl
      have e := congrArg w (powIdentity_436 D c h8Impl heq)
      have hSymbol_49 : w (coordinateWronskian D c 3 2) = q := by
        rw [hq, show coordinateWronskian D c 3 2 = -coordinateWronskian D c 2 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, hSymbol_49] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have hSymbol_27 : w (coordinateWronskian D c 1 0) = p := by
          rw [hp, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, hc2Impl, hSymbol_27]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := finsuppSingle_53.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact hEquivPermEqBy_7

  rw [hgoal, div_lt_iff₀ (pow_pos hNpos 4)]
  unfold maxNonnegativeNonnegative at integerInProof_16
  split_ifs at integerInProof_16 with finsuppSingle_53
  · have h := lt_of_le_of_lt integerInProof_16 (mul_lt_of_lt_one_left hXPos hw)
    rw [hgoal, div_lt_iff₀ (pow_pos hNpos 4)] at h
    exact h
  have algebraMapInProof_177 : ∀ k, derivativeInProof_2 D w δ (equivPermLam k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ k)) integerInProof_16
  have hLtOfLeOfLtDistinct : w (c 0) ≠ N := (lt_of_le_of_lt hc0 hMLtN).ne
  have hC1LeN : w (c 1) ≠ N := (lt_of_le_of_lt hc1 hMLtN).ne
  have hB0 : N * w (equivPerm_8 D δ c) ≤ w 2 * X := by
    have h := algebraMapInProof_177 0
    rw [show equivPermLam 0 c = c from rfl, derivativeEqMul_5 D w δ c hLtOfLeOfLtDistinct hc2Impl] at h
    exact h
  have hB1 : N * w (equivPerm_8 D δ (equivPermLam 1 c)) ≤ w 2 * X := by
    have h := algebraMapInProof_177 1
    rw [derivativeEqMul_5 D w δ (equivPermLam 1 c) (hSubmoduleEqOneLeIffNeZero_2 ▸ hC1LeN) (hSubmoduleEqOneLeIffNeZero_2 ▸ hc3), hSubmoduleEqOneLeIffNeZero_2] at h
    exact h
  have frameInProof_3 : N * w (equivPerm_6 D δ (equivPermLam 3 c)) ≤ w 2 * X := by
    have h := algebraMapInProof_177 3
    rw [derivativeEqMul_4 D w δ (equivPermLam 3 c) (hSymbol_44 ▸ hc3), hSymbol_44] at h
    exact h
  have hC0Impl := powLeMax_42 D w δ c N M Q (w 2 * X) hc2Impl hc3 hNpos.ne' hc0 hEquivPermEqBy_7
    (hle 1 3) hB0
  have hcomapImpl := powLeMax_42 D w δ (equivPermLam 1 c) N M Q (w 2 * X) hc3 hc2Impl hNpos.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact hEquivPermEqBy_7)
    (hle 0 2) hB1
  have hC3 := powLeMax_25 D w δ (equivPermLam 3 c) N (w 2 * X) hc3 hNpos.ne' frameInProof_3
  have hp1 : w (coordinateWronskian D (equivPermLam 1 c) 0 1) = p := by
    rw [hp, show coordinateWronskian D (equivPermLam 1 c) 0 1 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian, equivPermLam]; simp,
      Valuation.map_neg]
  have h13 : w (coordinateWronskian D (equivPermLam 1 c) 1 3) = w (coordinateWronskian D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, powIdentity_1046, map_pow] at hcomapImpl
  have hMBound : w (scaledDifferentialMinor D δ (equivPermLam 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine hC3.trans (max_le_max le_rfl ?_)
    have e1 : w (equivPermLam 3 c 1) = N := hc2Impl
    have e3Impl : w (coordinateWronskian D (equivPermLam 3 c) 2 3) = p := by
      rw [hp, show coordinateWronskian D (equivPermLam 3 c) 2 3 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian, equivPermLam]; simp,
        Valuation.map_neg]
    have e4 : w (coordinateWronskian D (equivPermLam 3 c) 1 3) ≤ Q := by
      rw [show coordinateWronskian D (equivPermLam 3 c) 1 3 = -coordinateWronskian D c 0 2 by simp only [coordinateWronskian, equivPermLam]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, e3Impl]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) e4)
      zero_le

  have hByIdentity_601 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have hqQ : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
            (mul_pos hMPos hQPos)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have hUnivBoundIdentity := univBound_24 D w c N hNpos (hc0.trans hMN) (hc1.trans hMN) hc2Impl hc3
    hByIdentity_601 hqQ
  have hHNposIdentity_2 := mulLtPow_5 N M Q q X hMLtN hMPos hXPos hNpos hqb hY
  have hPowEqBy_350 : p * Q < X * N ^ 4 := by
    rcases hUnivBoundIdentity with hAddSubgroupBound | h13
    · exact mulLtPow_10 N M Q p X (w 2) _ _ hMLtN hNpos hXPos hw hY hAddSubgroupBound hcomapImpl
        (powStrictBound_58 N M Q p X (w 2) _ hMLtN hXPos hNpos hQPos hPPos hw hMBound)
    · exact mulLtPow_10 N M Q p X (w 2) _ _ hMLtN hNpos hXPos hw hY h13 hC0Impl
        (powStrictBound_94 N M Q p X _ hMLtN hXPos hNpos
          (pow_le_pow_left₀ zero_le hR2Impl.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact hPowEqBy_350
  · exact hHNposIdentity_2

theorem nonnegativeLtX_2 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) :
    pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have finsuppSingle_53 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, integerInProof_16⟩, -⟩ := hfull
  have hBallIdentity_4 : SubMatrixRelEqCases D b := by
    have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) finsuppSingle_53 S.subgroupEquivIdentity hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact nonnegativeLtX D S.finsuppStrictBound S.δ0 b X h8Impl hBallIdentity_4.ne hBallIdentity_4.eq
      (hBallIdentity_4.atTopAlgebraMap 0 1 (by decide)) finsuppSingle_53 hX hs hz2 integerInProof_16 hIooIdentity
  · have hByIdentity_659 : SubMatrixRelEqCases D (existsFrameFlat b) := by
      have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) finsuppSingle_53 S.subgroupEquivIdentity hζ ha (i, true)).1
      rw [hb]; exact h
    have key := nonnegativeLtX D S.finsuppStrictBound S.δ0 (existsFrameFlat b) X h8Impl hByIdentity_659.ne hByIdentity_659.eq
      (hByIdentity_659.atTopAlgebraMap 0 1 (by decide)) finsuppSingle_53 hX hs hz2 integerInProof_16
      (by rw [unfoldMinCommEq, unfoldEquivPermEq_3 _ _ hBallIdentity_4.eq]; exact hIooIdentity)
    rwa [nonnegativeIdentity_34, unfoldLeAntisymmEq_22] at key

theorem addIdentity_1198 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem addEqI (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem unfoldLeAntisymmEq_32 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (existsFrameFlat b i) ≤ _
    rw [addIdentity_1198]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (existsFrameFlat b (i + 2)) := by
          rw [addIdentity_1198, addEqI]
      _ ≤ _ := Finset.le_sup (f := fun j => w (existsFrameFlat b j)) (Finset.mem_univ _)

theorem addIdentity_1261 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) i j = coordinateWronskian D b (i + 2) (j + 2) := by
  simp only [coordinateWronskian, addIdentity_1198]

theorem unfoldLeAntisymmEq_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_32]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (coordinateWronskian D (existsFrameFlat b) q.1 q.2) ≤ _
    rw [addIdentity_1261]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (coordinateWronskian D b q.1 q.2) ≤ _
    calc w (coordinateWronskian D b q.1 q.2) = w (coordinateWronskian D (existsFrameFlat b) (q.1 + 2) (q.2 + 2)) := by
          rw [addIdentity_1261, addEqI, addEqI]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem nonnegativeIdentity_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_32, addIdentity_1261, addIdentity_1261, max_comm]
  rfl

theorem unfoldMinCommEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio w (existsFrameFlat b) = smallerPairValuationRatio w b := by
  unfold smallerPairValuationRatio
  rw [unfoldLeAntisymmEq_32, min_comm]
  rfl

theorem unfoldLinearCombinationEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio
  rw [unfoldLeAntisymmEq_32]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem xIdentity_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (hIooIdentity : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) (hG : pairedWronskianRatio D w c * maxWronskianRatio D w c < X) (hs : ToMultisetCondition D w δ c)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) : w (submoduleInProof_673 D c) = X := by
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := max_le (hle 0) (hle 1)
  have hNmax : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : firstPairValuationRatio w c < 1 := by
    by_contra hcon
    unfold ToMultisetCondition at hs
    rw [ite_eq_right hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have hCeilLeIdentity : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ inlInr).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
      have : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
        unfold firstPairValuationRatio; rw [unfoldLeAntisymmEq_32]; rfl
      rw [this, div_eq_one_iff_eq inlInr.ne'] at h1
      exact h1
    have hValueIdentity : smallerPairValuationRatio w c = 1 := by
      unfold smallerPairValuationRatio; rw [hCeilLeIdentity, h23, min_self, div_self inlInr.ne']
    rw [hValueIdentity, one_pow] at hIooIdentity
    exact absurd (lt_of_le_of_lt hIooIdentity h2) (lt_irrefl _)
  have hmlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := (div_lt_one₀ inlInr).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [hNmax, max_eq_right h]
    · exfalso; rw [hNmax, max_eq_left h] at hmlt; exact lt_irrefl _ hmlt
  have hscImpl : smallerPairValuationRatio w c = firstPairValuationRatio w c := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [h23, min_eq_left hmN]
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := div_ne_zero hm0.ne' inlInr.ne'
  have hmem : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c :=
    (div_mul_cancel₀ _ inlInr.ne').symm
  have hEquivPermEqBy_8 : w (eighthPowerDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerDifference
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    apply le_antisymm
    · unfold eighthPowerGapRatio firstPairValuationRatio
      rw [div_pow, div_le_iff₀ (pow_pos inlInr 8), div_mul_cancel₀ _ (pow_ne_zero 8 inlInr.ne')]
      exact hEquivPermEqBy_8
    · rw [← hscImpl]; exact hIooIdentity
  have hbe : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at this
    rw [div_pow, div_left_inj₀ (pow_ne_zero 8 inlInr.ne')] at this
    exact this
  have hc3 : w (c 3) = maxCoordinateValuation w c := by
    by_contra h3
    have h3Impl : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
    have hvImpl : w (c 2 ^ 8 - c 3 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h3Impl zero_le (by norm_num)
    rw [← hdiff, hbe] at hvImpl
    exact absurd hvImpl (pow_lt_pow_left₀ hmlt zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : eighthPowerDifference c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold eighthPowerDifference; ring
    have hs2Impl : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have hSBound_4 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have hrestImpl : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' hs2Impl hSBound_4)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have hValuationIdentity_22 : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl hrestImpl
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe hValuationIdentity_22.ne
  have hOneBound_37 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have hExpIdentity_7 : weightedWronskianRatio D w c = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4 := by
    unfold weightedWronskianRatio
    rw [hnb, max_eq_left (mul_le_of_le_one_left' hOneBound_37),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ hEmNeZero) (pow_ne_zero _ hEmNeZero))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hMaxIdentity_8 : maxNonnegative_3 D w δ c = max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4) := by
    unfold maxNonnegative_3
    rw [ite_eq_right (by rw [hnb]; exact lt_irrefl _), hExpIdentity_7, max_eq_left zero_le]
  have hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 := by
    have hlt : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at hMaxIdentity_8
    have h4 : X ^ 2 = ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2) ^ 2 := by
      rcases le_total ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4) with h | h
      · calc X ^ 2 = _ := hMaxIdentity_8
          _ = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at hMaxIdentity_8; exact absurd hMaxIdentity_8 hlt.ne'
    rcases lt_trichotomy X ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have hE0 : 0 < maxWronskianRatio D w c := by
    by_contra h
    have h0 : maxWronskianRatio D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := maxWronskianRatio D w c) ?_ zero_le
    calc pairedWronskianRatio D w c * maxWronskianRatio D w c < X := hG
      _ = maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := by
    intro i j; unfold coordinateWronskian; exact Valuation.map_sub_swap w _ _
  have hPosOfMulPosRightIdentity : 0 < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_pos hE0 (pow_pos inlInr 2)
  have hunitInProof_6 := hs
  unfold ToMultisetCondition at hunitInProof_6
  rw [ite_eq_left hem] at hunitInProof_6
  have hPowIdentity_624 : w (coordinateWronskian D c 0 1) < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
    (div_lt_iff₀ (pow_pos inlInr 2)).1 hunitInProof_6.1
  have hPowIdentity_225 : w (coordinateWronskian D c 0 1) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
    lt_of_lt_of_le hPowIdentity_624 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have hSymbol_7 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    calc w (coordinateWronskian D c 2 3) ≤ max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := le_max_right _ _
      _ = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')).symm
      _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos inlInr 2)
  have hQ : max (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have hPowBound_74 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hAddLePmin : ∀ k, w (coordinateWronskian D c 3 k) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
        w (coordinateWronskian D c 2 k) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro k hk
      have hidImpl : c 3 * coordinateWronskian D c 2 k = c 2 * coordinateWronskian D c 3 k + c k * coordinateWronskian D c 2 3 := by unfold coordinateWronskian; ring
      refine lt_of_mul_lt_mul_left (a := maxCoordinateValuation w c) ?_ zero_le
      calc maxCoordinateValuation w c * w (coordinateWronskian D c 2 k) = w (c 3 * coordinateWronskian D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * coordinateWronskian D c 3 k + c k * coordinateWronskian D c 2 3) := by rw [hidImpl]
        _ ≤ max (w (c 2 * coordinateWronskian D c 3 k)) (w (c k * coordinateWronskian D c 2 3)) :=      Valuation.map_add w _ _
        _ < maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (coordinateWronskian D c 3 k) ≤ maxCoordinateValuation w c * w (coordinateWronskian D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk inlInr
          · calc w (c k) * w (coordinateWronskian D c 2 3) ≤ maxCoordinateValuation w c * w (coordinateWronskian D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hSymbol_7 inlInr
    have hii : ∀ i, w (coordinateWronskian D c i i) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i => by
      unfold coordinateWronskian; rw [sub_self, Valuation.map_zero]; exact hPosOfMulPosRightIdentity
    have memComplSingletonIff := hAddLePmin 0 hPowBound_74
    have h21 := hAddLePmin 1 h31
    have hAddSubgroupBound : w (coordinateWronskian D c 0 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact memComplSingletonIff
    have h12 : w (coordinateWronskian D c 1 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact h21
    have hAddNeZero_2 : w (coordinateWronskian D c 0 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hPowBound_74
    have h13 : w (coordinateWronskian D c 1 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact h31
    have h10Impl : w (coordinateWronskian D c 1 0) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hPowIdentity_225
    have h32 : w (coordinateWronskian D c 3 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hSymbol_7
    have hallImpl : ∀ i j, w (coordinateWronskian D c i j) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact hPowIdentity_225 | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h10Impl | exact h12
          | exact h13 | exact memComplSingletonIff | exact h21 | exact hSymbol_7 | exact hPowBound_74 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have hsup : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c q.1 q.2) := by
      rw [← hq]; unfold maxWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')
    exact lt_irrefl _ (hsup ▸ hallImpl q.1 q.2)
  have he : coordinateWronskian D c 3 0 * c 1 - coordinateWronskian D c 3 1 * c 0 = c 3 * coordinateWronskian D c 1 0 := by unfold coordinateWronskian; ring
  have logHeightLeFinrank : w (c 3 * coordinateWronskian D c 1 0) < max (w (c 0)) (w (c 1)) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc maxCoordinateValuation w c * w (coordinateWronskian D c 0 1) < maxCoordinateValuation w c * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_lt_mul_of_pos_left hPowIdentity_624 inlInr
      _ = firstPairValuationRatio w c * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hkeyImpl : w (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with h01Impl | h01Impl
    · rw [max_eq_left h01Impl] at logHeightLeFinrank hsum
      have hu : w (coordinateWronskian D c 3 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have hvImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
          rcases le_total (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (coordinateWronskian D c 3 0 * c 1) = w (coordinateWronskian D c 3 1) * w (c 0) := by
          rw [show coordinateWronskian D c 3 0 * c 1 = coordinateWronskian D c 3 1 * c 0 + c 3 * coordinateWronskian D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hvImpl]; exact logHeightLeFinrank.trans_eq (mul_comm _ _)
        have h2 : w (coordinateWronskian D c 3 0 * c 1) < w (coordinateWronskian D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, hvImpl]
          calc w (coordinateWronskian D c 3 0) * w (c 1) ≤ w (coordinateWronskian D c 3 0) * w (c 0) := mul_le_mul' le_rfl h01Impl
            _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 0 = coordinateWronskian D c 3 0 * (c 0 + c 1) - c 3 * coordinateWronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hu, hsum]
        exact logHeightLeFinrank.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right h01Impl] at logHeightLeFinrank hsum
      have hvImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        by_contra hvImpl
        have hv' := lt_of_le_of_ne (hP 3 1) hvImpl
        have hu : w (coordinateWronskian D c 3 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
          rcases le_total (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ hvImpl
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (coordinateWronskian D c 3 0 * c 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (coordinateWronskian D c 3 0 * c 1) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
          rw [show coordinateWronskian D c 3 0 * c 1 = coordinateWronskian D c 3 1 * c 0 + c 3 * coordinateWronskian D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (coordinateWronskian D c 3 1) * w (c 0) ≤ w (coordinateWronskian D c 3 1) * w (c 1) := mul_le_mul' le_rfl h01Impl
              _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact logHeightLeFinrank.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 1 = coordinateWronskian D c 3 1 * (c 0 + c 1) + c 3 * coordinateWronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, hvImpl, hsum]
        simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hvImpl, hsum]
        exact logHeightLeFinrank.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : submoduleInProof_673 D c = (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold submoduleInProof_673 coordinateWronskian; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, hkeyImpl, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 inlInr.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem xIdentity_154 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (_htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) :
    S.finsuppStrictBound (submoduleInProof_673 D (resultantIffRoots s b)) = X := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_179 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, s)).1
  have hAlgebraMapIdentity_177 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, false)).1
  subst hb
  refine xIdentity_163 D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X hAlgebraMapIdentity_179.ne
    hAlgebraMapIdentity_179.eq hw2Impl ?_ ?_ hs hz2
  · cases s
    · exact hIooIdentity
    · show smallerPairValuationRatio S.finsuppStrictBound (existsFrameFlat _) ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat _)
      rw [unfoldMinCommEq_2,
        unfoldLinearCombinationEq _ (evalEqZero_3 (algebraMap K F z) i a) hAlgebraMapIdentity_177.eq]
      exact hIooIdentity
  · cases s
    · exact hG
    · show pairedWronskianRatio D S.finsuppStrictBound (existsFrameFlat _) * maxWronskianRatio D S.finsuppStrictBound (existsFrameFlat _) < X
      rw [nonnegativeIdentity_25, unfoldLeAntisymmEq_18]
      exact hG

theorem powBoundInProof_1602 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8) :
    w (submoduleInProof_673 D c) ^ 2 ≤ weightedWronskianRatio D w c := by
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have hOneBound_37 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    rw [firstPairValuationRatio]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) inlInr
  have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * firstPairValuationRatio w c ^ 4 := by
    rw [weightedWronskianRatio, hnb, max_eq_left (mul_le_of_le_one_left' hOneBound_37)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hEmNeZero) (pow_ne_zero 8 hEmNeZero))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c := by
    rw [firstPairValuationRatio, div_mul_cancel₀ _ inlInr]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1 := by
      simp only [coordinateWronskian, map_add]; ring
    rw [e, maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (submoduleInProof_673 D c) ≤ maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 := by
    rw [submoduleInProof_673, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 inlInr) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ^ 2 * (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 * maxCoordinateValuation w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (maxCoordinateValuation w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (submoduleInProof_673 D c) ^ 2 ≤ (maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = maxWronskianRatio D w c ^ 4 * firstPairValuationRatio w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem xEqY_66 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem algebraMapMapOfNatLt_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 ∧ S.finsuppStrictBound 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨xEqY_66 ((Valuation.ne_zero_iff _).mpr hNeInProof)
    ((Valuation.ne_zero_iff _).mpr hNeInProof) (S.size d 2) ?_, hs⟩
  rw [S.hPrimrecSuccEqZero, h2]; exact S.const d 2

theorem univSupInsertEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [maxCoordinateValuation, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem matrixConsValZeroEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c ∧ eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (existsFrameFlat c) = smallerPairValuationRatio w c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    rw [univSupInsertEq, univSupInsertEq]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
      simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [eighthPowerGapRatio, eighthPowerGapRatio, hA, hbe]
  · rw [smallerPairValuationRatio, smallerPairValuationRatio, hA]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem reduceIteEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    eighthPowerGapRatio w (resultantIffRoots s c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (resultantIffRoots s c) = smallerPairValuationRatio w c := by
  cases s
  · simp [resultantIffRoots]
  · simp only [resultantIffRoots, ↓reduceIte]
    exact (matrixConsValZeroEq w c heq).2

theorem oneStrictBound_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hNeInProof : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hIooIdentity : smallerPairValuationRatio w b ^ 8 ≤ eighthPowerGapRatio w b) (s : Bool)
    (hs : ToMultisetCondition D w δ (resultantIffRoots s b)) : firstPairValuationRatio w (resultantIffRoots s b) < 1 := by
  have hsdImpl := reduceIteEq w b heq s
  have hne' : ∀ j, resultantIffRoots s b j ≠ 0 := by
    intro j; cases s
    · simpa [resultantIffRoots] using hNeInProof j
    · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, hNeInProof]
  have hpos : 0 < maxCoordinateValuation w (resultantIffRoots s b) := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold ToMultisetCondition at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (matrixConsValZeroEq w (resultantIffRoots s b) (by
      cases s
      · simpa [resultantIffRoots] using heq
      · simp only [resultantIffRoots, ↓reduceIte, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, firstPairValuationRatio, le_div_iff₀ hpos, one_mul] at h
    rw [firstPairValuationRatio, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hscImpl : 1 ≤ smallerPairValuationRatio w (resultantIffRoots s b) := by
      rw [smallerPairValuationRatio, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [hsdImpl.1, hsdImpl.2] at *
    have := one_le_pow₀ (n := 8) hscImpl
    exact absurd (lt_of_lt_of_le h2 (this.trans hIooIdentity)) (lt_irrefl _)

theorem algebraMapInProof_115 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) :
    SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hs S.subgroupEquivIdentity hz' ha (i, false)).1
  simpa [subMemSubmodule, resultantIffRoots] using this

theorem algebraMapHsLt (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (d : S.Dir) :
    firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 ∧ ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s b) := by
  subst hb
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  have hem := oneStrictBound_40 D S.finsuppStrictBound S.δ0 _ aevalElim_16.ne aevalElim_16.eq hIooIdentity s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem powBoundInProof_1192 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (d : S.Dir) (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 ∧ eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ≤ X := by
  have hradImpl := (algebraMapHsLt hC hT S a z hz ha i b hb hIooIdentity s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((algebraMapMapOfNatLt_2 S d).1 ▸
    (algebraMapMapOfNatLt_2 S d).2) (S.ap d) hz' ha (i, s)).2
  have hch' : subMemSubmodule a (algebraMap K F z) (i, s) = resultantIffRoots s b := by simp [subMemSubmodule, hb]
  rw [hch'] at hch
  have hz2 : maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 := (hch hradImpl).1 ▸ htop.1.2.2.2 d
  have hsdImpl := reduceIteEq (S.w d) b aevalElim_16.eq s
  have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 := by
    rw [hsdImpl.1]
    refine lt_of_lt_of_le hdrop ?_
    rw [← hsdImpl.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [smallerPairValuationRatio, firstPairValuationRatio]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have hgeImpl : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) := by
    rw [maxNonnegative_3, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (hgeImpl.trans hz2)

theorem xLtY_18 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ logLeNatAbs x < logLeNatAbs y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem absurdNotLeLe_2 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra hc
  exact absurd h (not_le.mpr (xLtY_18 hx (Or.inr (not_le.mp hc))))

theorem mulEqAdd_164 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_216 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem subIdentity_254 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (hw2Impl : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with hAEqAdd
  have hA : w A = 1 := by rw [hAEqAdd, w.map_div, heq, div_self hc1.ne']
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [hAEqAdd]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ hw2Impl)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have e3Impl : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have e4 : w (A ^ 8 - 1) = 1 := by
    have := step _ e3Impl
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, e3Impl, this, one_mul]
  exact absurd tailInProof_5 (by rw [e4]; exact lt_irrefl _)

theorem powIdentity_885 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : firstPairValuationRatio w c < 1) (hIooIdentity : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) :
    eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 ∧ smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by rwa [firstPairValuationRatio, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have e := univSupInsertEq w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have hscImpl : smallerPairValuationRatio w c = firstPairValuationRatio w c := by rw [smallerPairValuationRatio, firstPairValuationRatio, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (hscImpl ▸ hIooIdentity), hscImpl⟩
  rw [eighthPowerGapRatio, firstPairValuationRatio, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem xEqPow_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hOneBound_37 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8) (hG : pairedWronskianRatio D w c * maxWronskianRatio D w c < X)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) : X = maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    rw [firstPairValuationRatio]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have hmxImpl : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = firstPairValuationRatio w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37)
  have hp : weightedWronskianRatio D w c = (maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2) ^ 2 := by
    rw [weightedWronskianRatio, hmxImpl, hnb]
    field_simp
  have hz : maxNonnegative_3 D w δ c = max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) := by
    rw [maxNonnegative_3, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem nonnegativeIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s c) = pairedWronskianRatio D w c ∧ maxWronskianRatio D w (resultantIffRoots s c) = maxWronskianRatio D w c := by
  cases s
  · simp [resultantIffRoots]
  simp only [resultantIffRoots, ↓reduceIte]
  have hA := (matrixConsValZeroEq w c heq).1
  have hτ : ∀ i, existsFrameFlat c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = existsFrameFlat c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [pairedWronskianRatio, pairedWronskianRatio, hA]
    simp only [coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [maxWronskianRatio, maxWronskianRatio, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : coordinateWronskian D (existsFrameFlat c) q.1 q.2 = coordinateWronskian D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [coordinateWronskian, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [coordinateWronskian]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem powIdentity_578 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b)
    (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool) (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b))
    (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) (d : S.Dir)
    (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    (∀ j, resultantIffRoots s b j ≠ 0) ∧ firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) = firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 8 ∧
      X = maxWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) ^ 2 * firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 2 ∧
      ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s b) ∧ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ≤ X ∧
      S.w d (resultantIffRoots s b 0) = S.w d (resultantIffRoots s b 1) ∧
      S.w d (resultantIffRoots s b 0 / resultantIffRoots s b 1 - 1) < 1 := by
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hNeInProof : ∀ j, resultantIffRoots s b j ≠ 0 := by
    intro j; cases s
    · simpa [resultantIffRoots] using aevalElim_16.ne j
    · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, aevalElim_16.ne]
  obtain ⟨hem, hradImpl⟩ := algebraMapHsLt hC hT S a z hz ha i b hb hIooIdentity s hs d
  have hsdImpl := reduceIteEq S.finsuppStrictBound b aevalElim_16.eq s
  have hne' := nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s
  have disjointInProof_23 : smallerPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) := by rwa [hsdImpl.1, hsdImpl.2]
  have hnb := (powIdentity_885 S.finsuppStrictBound (resultantIffRoots s b) (hNeInProof 0) hem disjointInProof_23).1
  have hw2Impl := S.small
  push_cast at hw2Impl
  have hOneBound_37 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.finsuppStrictBound.map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hX := xEqPow_9 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) X hOneBound_37 (hNeInProof 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨hSymbol_59, hlt, symbolInProof_6⟩ :=
    powBoundInProof_1192 hC hT S a z X hz ha htop i b hb hIooIdentity s hs d hdrop
  have hpos : 0 < maxCoordinateValuation (S.w d) (resultantIffRoots s b) := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) le_sup_left
  have hlt' : S.w d (resultantIffRoots s b 0 ^ 8 - resultantIffRoots s b 1 ^ 8) <
      max (S.w d (resultantIffRoots s b 0)) (S.w d (resultantIffRoots s b 1)) ^ 8 := by
    rw [eighthPowerGapRatio, firstPairValuationRatio, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have hSymbol_10 : S.w d 2 < 1 := (algebraMapMapOfNatLt_2 S d).1 ▸ hw2Impl
  obtain ⟨h01Impl, hA⟩ := subIdentity_254 (S.w d) (resultantIffRoots s b) (hNeInProof 1) hSymbol_10 hlt'
  exact ⟨hNeInProof, hem, hnb, hX, hradImpl, hSymbol_59, symbolInProof_6, h01Impl, hA⟩

theorem powBoundInProof_1432 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem powBoundInProof_1482 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have h8Impl : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := powBoundInProof_1432 w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem injectiveIdentityIdentity_6 {F : Type} [Field F] (h A detIsHomogeneous dA sh sAImpl injectiveIdentity E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (detIsHomogeneous / h) *
        (((E + h ^ 8 * injectiveIdentity + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * detIsHomogeneous -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * detIsHomogeneous + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (detIsHomogeneous / h) * A ^ 8 * 4 * ((sAImpl * detIsHomogeneous - sh * dA) / (A * h)) =
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * ((injectiveIdentity / 2 - 4 * A ^ 7 * sAImpl - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem lamBound_62 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : eighthPowerDifference c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := powBoundInProof_1482 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have listHeightLog : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [eighthPowerDifference, h1]
  have hbeqImpl : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [eighthPowerDifference]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, coordinateWronskian, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hValuationEqOne : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hCastSuccIdentity : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, hValuationEqOne, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have symbolInProof_6 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [equivPermLam_2, ← hbeqImpl]
    generalize symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [eighthPowerDifference]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := injectiveIdentityIdentity_6 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) listHeightLog hu0 h2
  rw [← hsym, ← hCastSuccIdentity, ← hla] at key
  rw [symbolInProof_6]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr listHeightLog)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem powIdentity_430 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem addIdentity_1090 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedCoordinateMinor D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem symbolEqMul_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, scaledDifferentialMinor, addIdentity_1090, symbol,
    powIdentity_430 D _ _ h1, powIdentity_430 D _ _ h3]
  field_simp
  ring

theorem symbolLeMax_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [symbolEqMul_2 D δ c hc, map_mul]
  have mulIdentity_213 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [mulIdentity_213, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem symbolLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have hwA : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have germInProof_15 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ hwA]
  have formHeightInProof_11 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ derivationInProof_133]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left germInProof_15 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left formHeightInProof_11 _) (mul_le_mul_right (le_max_right _ _) _)

theorem powStrictBound_149 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem ltOfLtOfLeZeroLtIffEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio w c < 1) :
    w (c 3) = maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by rwa [firstPairValuationRatio, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have e := univSupInsertEq w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    by_contra hNeInProof
    have hLtOfLeOfNeIdentity : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) hNeInProof
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 hNeInProof
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := powStrictBound_149 w (c 0) (c 3) (c 1) _ h0 hLtOfLeOfNeIdentity h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra hNeInProof
  have isUnitInProof_123 : w (c 2) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 2) hNeInProof
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := powStrictBound_149 w (c 1) (c 2) (c 0) _ h1 isUnitInProof_123 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem powIdentity_429 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio w c < 1) (h01Impl : w (c 0) = w (c 1))
    (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c) (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2) :
    w (c 3) = maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧ w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  obtain ⟨h3, h2⟩ := ltOfLtOfLeZeroLtIffEq w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have symbolInProof_4 : firstPairValuationRatio w c * N = w (c 1) := by
    rw [firstPairValuationRatio, h01Impl, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have hPowEqDivMulCancel_3 : firstWronskianRatio D w c * N ^ 2 = w (coordinateWronskian D c 0 1) := by rw [firstWronskianRatio, hN, div_mul_cancel₀ _ hn2]
  have hnn' : pairedWronskianRatio D w c * N ^ 2 = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    rw [pairedWronskianRatio, hN, div_mul_cancel₀ _ hn2]
  have valuationEp : maxWronskianRatio D w c * N ^ 2 = P := by rw [maxWronskianRatio, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, valuationEp]
  rw [hN] at hpos h3 h2
  have hle : w (coordinateWronskian D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hPosOfMulPosRightIdentity : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← symbolInProof_4]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : pairedWronskianRatio D w c * N ^ 2 < P := by
    rw [← valuationEp]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have matrixInProof_123 : w (coordinateWronskian D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have matrixInProof_157 : w (coordinateWronskian D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have maxInProof_115 : w (c 1) * w (coordinateWronskian D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left matrixInProof_157 hpos)
  have hMaxEqMapAdd_2 : w (coordinateWronskian D c 0 3) < P := by
    have e : c 1 * coordinateWronskian D c 0 3 = c 3 * coordinateWronskian D c 0 1 + c 0 * coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_add (c 3 * coordinateWronskian D c 0 1) (c 0 * coordinateWronskian D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h01Impl] at h
    have k1Impl : N * w (coordinateWronskian D c 0 1) < w (c 1) * P := by
      rw [← hPowEqDivMulCancel_3, ← symbolInProof_4, ← valuationEp]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have k2Impl : w (c 1) * w (coordinateWronskian D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt k1Impl k2Impl)) zero_le
  have valueEqZero_94 : w (coordinateWronskian D c 1 2) < P := by
    have e : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_sub (c 2 * coordinateWronskian D c 1 3) (c 1 * coordinateWronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) maxInProof_115)) zero_le
  have hMaxEqMapAdd : w (coordinateWronskian D c 0 2) < P := by
    have e : c 3 * coordinateWronskian D c 0 2 = c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_sub (c 2 * coordinateWronskian D c 0 3) (c 0 * coordinateWronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, h01Impl] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hMaxEqMapAdd_2 hpos) maxInProof_115)) zero_le
  have hd : ∀ i, w (coordinateWronskian D c i i) < P := fun i => by
    simp only [coordinateWronskian, sub_self, map_zero]; exact hPosOfMulPosRightIdentity
  have hs : ∀ i j, w (coordinateWronskian D c i j) < P → w (coordinateWronskian D c j i) < P := fun i j h => by
    rwa [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, w.map_neg]
  have hallImpl : ∀ i j : Fin 4, w (coordinateWronskian D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact matrixInProof_123 | exact hMaxEqMapAdd | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hlt | exact matrixInProof_157
      | exact hs 0 1 matrixInProof_123 | exact hs 0 2 hMaxEqMapAdd | exact hs 0 3 hMaxEqMapAdd_2 | exact hs 1 2 valueEqZero_94
      | exact hs 1 3 hlt | exact hs 2 3 matrixInProof_157
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ hallImpl q.1 q.2)

theorem powIdentity_1035 {F : Type} [Field F] (h u la A DA powIdentity_1226 powIdentity_1224 powIdentity_1225 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((powIdentity_1226 * (-h⁻¹ ^ 2 * (la * h)) - powIdentity_1225 * (8 * A ^ 7 * DA)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * powIdentity_1226 + 8 * h ^ 7 * u * powIdentity_1224) * (la * h) -
          powIdentity_1224 * (h ^ 8 * (8 * A ^ 7 * DA) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * DA * (4 * (h * powIdentity_1225 + h⁻¹ * powIdentity_1224)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem addBound_628 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem subLeMax_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, equivPermLam_2 D δ b = 0 := fun b => by simp [equivPermLam_2, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have hLamLeA : lam D (existsFrameFlat c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : eighthPowerDifference c = 0 := by
      have e : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [eighthPowerDifference]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, eighthPowerDifference b = 0 → equivPermLam_2 D δ b = 0 := fun b hb => by simp [equivPermLam_2, hb]
    rw [h0 _ (hEquivPermIdentity_4 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have listHeightLog : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : eighthPowerDifference c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [eighthPowerDifference]
    field_simp

  have hMulIdentity_96 : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference]
    field_simp

  have hEquivPermEqPow_3 : eighthPowerDifference c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference]
    field_simp
  have e1 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [equivPermLam_2, hMulIdentity_96, ← hbe]
    ring
  have e2 : equivPermLam_2 D δ (existsFrameFlat c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [equivPermLam_2, hEquivPermIdentity_4, hLamLeA]
    show eighthPowerDifference c * -lam D c * symbol D δ (eighthPowerDifference c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [hEquivPermEqPow_3, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have isHomogeneousTotalDegree_4 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, coordinateWronskian, smul_eq_mul]
    field_simp

  have hPowIdentity_532 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hValuationEqOne : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := powBoundInProof_1482 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← hBallIdentity_2] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [hBallIdentity_2]
    ring
  have key := powIdentity_1035 (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E listHeightLog hu h2
  have hdiff : equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, hPowIdentity_532, hValuationEqOne, isHomogeneousTotalDegree_4, hδ, smul_eq_mul]

  have hy := addBound_628 w δ hap (c 1 / c 3) listHeightLog
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have hZImpl : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 listHeightLog)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hZImpl)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem lamIdentity_135 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (_hClosedBallMembership : X ≠ 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1)) :
    S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) ∧ S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ S.finsuppStrictBound (c 0 / c 1) = 1 ∧
      S.finsuppStrictBound (c 0 / c 1 - 1) = 1 ∧ S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c) ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.finsuppStrictBound (lam D c) := by
  have hne0 : ∀ j, S.finsuppStrictBound (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have hMapDivIdentity : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := by
    refine xEqY_66 (hne0 0) (hne0 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), h01Impl]
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  have hr : firstWronskianRatio D S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have h := hradImpl
    unfold ToMultisetCondition at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c * firstPairValuationRatio S.finsuppStrictBound c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (maxWronskianRatio D S.finsuppStrictBound c)
    have e : maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2 = maxWronskianRatio D S.finsuppStrictBound c * firstPairValuationRatio S.finsuppStrictBound c ^ 2 * maxWronskianRatio D S.finsuppStrictBound c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, hplImpl⟩ := powIdentity_429 D S.finsuppStrictBound c hc heq hem hMapDivIdentity hr.1 hnn
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := h3 ▸ hne0 3
  have hM : S.finsuppStrictBound (c 1) ≠ 0 := hne0 1
  have hMaxIdentity_19 : firstPairValuationRatio S.finsuppStrictBound c = S.finsuppStrictBound (c 1) / maxCoordinateValuation S.finsuppStrictBound c := by rw [firstPairValuationRatio, hMapDivIdentity, max_self]
  have hA1 : S.finsuppStrictBound (c 0 / c 1) = 1 := by rw [map_div₀, hMapDivIdentity, div_self hM]
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    rw [eighthPowerGapRatio, hMaxIdentity_19, div_pow] at h
    exact (div_left_inj₀ (pow_ne_zero 8 hN)).mp h
  have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
      simp only [eighthPowerDifference]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have hMatrixNeNe : S.finsuppStrictBound (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with hAEqAdd
    have hle : S.finsuppStrictBound (A - 1) ≤ 1 :=
      (S.finsuppStrictBound.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.finsuppStrictBound (A ^ k + 1) ≤ 1 := fun k =>
      (S.finsuppStrictBound.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.finsuppStrictBound ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have h8Impl : S.finsuppStrictBound (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.finsuppStrictBound (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [tailInProof_5] at h8Impl
    exact lt_irrefl _ h8Impl
  have hSymbol_15 : S.finsuppStrictBound (coordinateWronskian D c 3 1) = maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    rw [show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg, hplImpl]
  have hla : S.finsuppStrictBound (lam D c) =
      maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 / (S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c) := by
    rw [lam, map_div₀, map_mul, hSymbol_15, h3]
  have hD : D (c 0 / c 1) = -coordinateWronskian D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨hMapDivIdentity, h3, hA1, hMatrixNeNe, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, hMaxIdentity_19]
    field_simp
  · have e1 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [firstWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2
        = firstWronskianRatio D S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [hMaxIdentity_19]
          field_simp
  · have e1 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, hMapDivIdentity, h3, hla]
    calc scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)
        = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 *
            (maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)) := mul_div_assoc _ _ _
      _ < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c *
            (maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [hMaxIdentity_19]
          field_simp

theorem lamIdentity_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, coordinateWronskian, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem ltOfLeOfLtZeroLeLt_5 {x y : Γ} (hx : x ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs y) with h1 | h1 | h1
  · exact h1
  · exact absurd (xEqY_66 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (xLtY_18 (x := y) (y := x) hx (Or.inr h1)).le)

theorem symbolLtLam {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (hLamNeZero : lam D c ≠ 0) (hA1 : S.finsuppStrictBound (c 0 / c 1) = 1)
    (hDA : S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c))
    (hmi : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.finsuppStrictBound (lam D c)) :
    S.finsuppStrictBound (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.finsuppStrictBound (lam D c) := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt_2 S d).2
  have hOneBound_37 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.finsuppStrictBound.map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hPowEqU : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by
    rw [← S.finsuppStrictBound.map_mul]; norm_num
  have hByIdentity_558 : S.finsuppStrictBound 8 < 1 := by
    rw [hPowEqU]; exact lt_of_le_of_lt (mul_le_mul_left hOneBound_37 _) (by rw [one_mul]; exact hw2Impl)
  have hPowEqMatrix : S.finsuppStrictBound (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hLamNeZero
  have hADistinct_2 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have hAevalDistinct_3 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.finsuppStrictBound (D (c 1 / c 3) / (c 1 / c 3))) (S.finsuppStrictBound (D (c 0 / c 1) / (c 0 / c 1))) =
      S.finsuppStrictBound (lam D c) := by
    rw [lamIdentity_68 D c hc, S.finsuppStrictBound.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have finsuppSingle_53 : S.finsuppStrictBound 8 * S.finsuppStrictBound (lam D c) < S.finsuppStrictBound (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hPowEqMatrix) hByIdentity_558
  have hKC := symbolLeMax_7 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have hMulEqLeTrans_2 := symbolLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) hADistinct_2 hAevalDistinct_3
  rw [hmax] at hMulEqLeTrans_2
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.finsuppStrictBound (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.finsuppStrictBound 8 * S.finsuppStrictBound (lam D c) := by
    rw [S.finsuppStrictBound.map_mul, hPowEqU, mul_assoc]
    exact mul_le_mul_right hMulEqLeTrans_2 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.finsuppStrictBound.map_add _ _) (max_lt ?_ (h3.trans_lt finsuppSingle_53))
  exact lt_of_le_of_lt (S.finsuppStrictBound.map_sub _ _) (max_lt (hKC.trans_lt finsuppSingle_53) hmi)


theorem lamLtX {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (_hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hLamNeZero : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact hClosedBallMembership hX'.symm
  have polynomialPadicAlgCl_2 := symbolLtLam S c hc d hLamNeZero hA1 hDA hmi
  have hB : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) hLamNeZero)
  have hE0 : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have hspImpl : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) *
          S.finsuppStrictBound (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) * S.finsuppStrictBound (lam D c) := by
      rw [← hX', ← S.finsuppStrictBound.map_mul]; ring_nf
    rw [hspImpl, hXs]
    exact mul_lt_mul_of_pos_left polynomialPadicAlgCl_2 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr hClosedBallMembership
  have hNeInProof := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr h0
  have hlg := ltOfLeOfLtZeroLeLt_5 hNeInProof (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccEqZero_3]) hE0
  rw [← S.size d] at hlg
  exact xLtY_18 hClosedBallMembership (Or.inr hlg)

theorem lamIdentity_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [submoduleInProof_673, lam, coordinateWronskian, map_add, smul_eq_mul]
  field_simp
  ring

theorem ltTrichotomyAbsurdLt_2 {x X : Γ} (hx : x ≠ 0) (hClosedBallMembership : X ≠ 0) (ho : primrecSucc x = primrecSucc X)
    (h : x < X) : logLeNatAbs x < logLeNatAbs X := by
  rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs X) with hl | hl | hl
  · exact hl
  · exact absurd (xEqY_66 hx hClosedBallMembership hl ho) h.ne
  · exact absurd (xLtY_18 hx (Or.inr hl)) (not_lt.mpr h.le)
end submoduleInProof_516
end Arithmetic.FourTermEighthPowers
end
end
