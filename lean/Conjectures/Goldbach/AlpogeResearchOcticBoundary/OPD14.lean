import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD13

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

theorem unfoldLeAntisymmEq_37 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [unfoldOneIdentityEq_2 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := iIdentity_28 q i
    rw [← unfoldOneIdentityEq_2 w a hζ]
    exact Finset.le_sup (f := fun j => w (subMemSubmodule a ζ q j)) (Finset.mem_univ j)

theorem mulIdentity_1432 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    coordinateWronskian D (subMemSubmodule a ζ q) i j =
      detFinThree_7 ζ q i * detFinThree_7 ζ q j * coordinateWronskian D a (detFinThree_6 q i) (detFinThree_6 q j) := by
  have hc : ∀ k, D (detFinThree_7 ζ q k) = 0 := by
    intro k; unfold detFinThree_7; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [coordinateWronskian, mulIdentity_1476, D.leibniz, hc, smul_eq_mul]
  ring

theorem unfoldOneIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 : ∀ k, w (detFinThree_7 ζ q k) = 1 := by
    intro k; unfold detFinThree_7; split_ifs
    · exact oneIdentity_205 w hζ
    · exact w.map_one
  have hvImpl : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q) i j) =
      w (coordinateWronskian D a (detFinThree_6 q i) (detFinThree_6 q j)) := by
    intro i j
    rw [mulIdentity_1432 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_37 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [hvImpl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D a p.1 p.2))
      (Finset.mem_univ (detFinThree_6 q p.1, detFinThree_6 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := iIdentity_28 q p.1
    obtain ⟨j, hj⟩ := iIdentity_28 q p.2
    have : w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D (subMemSubmodule a ζ q) i j) := by rw [hvImpl, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem valueNeZero_371 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : subMemSubmodule a ζ q j ≠ 0 := by
  rw [mulIdentity_1476]
  refine mul_ne_zero ?_ (ha _)
  unfold detFinThree_7; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem valuePos_253 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < maxCoordinateValuation w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem oneBound_258 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairValuationRatio w b ≤ 1 := by
  unfold firstPairValuationRatio
  rw [div_le_one₀ (valuePos_253 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem valueNeZero_361 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairValuationRatio w b ≠ 0 := by
  unfold firstPairValuationRatio
  refine div_ne_zero ?_ (valuePos_253 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem valueNeZero_477 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) : maxWronskianRatio D w a ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valuePos_253 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.atTopAlgebraMap 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem oneIdentity_252 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b)
    (hl : w (b 0) < maxCoordinateValuation w b ∨ w (b 1) < maxCoordinateValuation w b) : eighthPowerGapRatio w b = 1 := by
  have hn := (valuePos_253 w b hb).ne'
  unfold eighthPowerGapRatio eighthPowerDifference
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = maxCoordinateValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = maxCoordinateValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem finCasesEq_23 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : existsFrameFlat (subMemSubmodule a ζ (i, !s)) = subMemSubmodule a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat]

theorem qDistinct_2 : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      detFinThree_6 q j = detFinThree_6 c j' := by
  decide

theorem valueEqZero_1409 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_13]; rfl

theorem qEqC {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ c) < 1)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q)) : q = c := by
  have hcd : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ c) < 1 := oneStrictBound_86 S d _ hc
  by_cases h : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1
  · exact qIdentity_28 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold ToMultisetCondition at hq
  rw [ite_eq_right h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, finCasesEq_23] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := qDistinct_2 q c e' e
  have hb0Impl : subMemSubmodule a ζ q 0 ≠ 0 := valueNeZero_371 a hζ hs.ne q 0
  have hc0 : subMemSubmodule a ζ c 0 ≠ 0 := valueNeZero_371 a hζ hs.ne c 0
  have hUnfoldIdentity_7 : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) = 1 :=
    le_antisymm (oneBound_258 _ _ hb0Impl) (not_lt.mp h)
  have hnd := (valuePos_253 (S.w d) _ hb0Impl).ne'
  have hm : max (S.w d (subMemSubmodule a ζ q 0)) (S.w d (subMemSubmodule a ζ q 1)) = maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q) :=
    (div_eq_one_iff_eq hnd).mp hUnfoldIdentity_7
  have finsuppSingle_53 : S.finsuppStrictBound (subMemSubmodule a ζ c j') < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ c) := by
    have hcc := hc
    unfold firstPairValuationRatio at hcc
    rw [div_lt_one₀ (valuePos_253 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  rw [unfoldLeAntisymmEq_37 S.finsuppStrictBound a hζ, hk'] at finsuppSingle_53
  have e1 : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := (detFinThree (fun g => mapEqZeroSize S d g) a).2
  have hlt : logLeNatAbs (S.w d (subMemSubmodule a ζ q j)) < logLeNatAbs (maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q)) := by
    rw [S.size d, unfoldOneIdentityEq_2 S.finsuppStrictBound a hζ q j, hj, ← unfoldOneIdentityEq_2 S.finsuppStrictBound a hζ c j',
      unfoldLeAntisymmEq_37 (S.w d) a hζ q, e1, hk']
    exact withZeroNeZeroIffExistsLt ((S.finsuppStrictBound.ne_zero_iff).mpr (valueNeZero_371 a hζ hs.ne c j')) (S.hPrimrecSuccEqZero _)
      (S.hPrimrecSuccEqZero _) finsuppSingle_53
  have hlt' : S.w d (subMemSubmodule a ζ q j) < maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q) := xLtY hnd hlt
  have h1 := oneIdentity_252 (S.w d) _ hb0Impl hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem notAlgebraMap_4 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
      xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) :
    ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro algebraMapInProof_156
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have constantCoeffDivisibility := ((carrierInProof_16 q).2 hq).1
  obtain ⟨-, argumentInProof⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := argumentInProof d
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := fun g => mapEqZeroSize S d g
  have hb0Impl := valueNeZero_371 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((maxInProof_111 hw (subMemSubmodule a (algebraMap K F z) q)).mul
    (detFinThree_5 D hw (subMemSubmodule a (algebraMap K F z) q))).pow 2)).pow 2
  rw [unfoldOneIdentityEq D S.finsuppStrictBound a hζ hD q] at hR
  have h2 : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero
  have hL : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (valueNeZero_361 S.finsuppStrictBound _ hb0Impl) (valueNeZero_477 S.finsuppStrictBound a hs))
  have eRImpl : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 =
      (S.finsuppStrictBound 2 * S.finsuppStrictBound 2) * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) ≤
      logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2) := by
    rw [← hlg, constantCoeffDivisibility, ← hR.2]
    exact negLeNegIffLogLeLogLe (by rw [← constantCoeffDivisibility]; exact hxd) algebraMapInProof_156
  have l2Impl := negLeNegIffLogLeLogLe hL hlowImpl
  rw [eRImpl, mulBoundInProof_5 (mul_ne_zero h2 h2) hL, mulBoundInProof_5 h2 h2] at l1
  have expLeNorm : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := withZeroNeZeroIffExistsLt h2 (S.hPrimrecSuccEqZero 2) (S.hPrimrecSuccEqZero 1) (by rw [S.finsuppStrictBound.map_one]; exact S.small)
    rwa [S.finsuppStrictBound.map_one, valueEqZero_1409] at this
  linarith

theorem equivPermIdentity_49 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  simp [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]
  ring

theorem powEqAddIdentity {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 m1 prodEqMul H invPosCastPosLt hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2Impl ≠ 0) (h3 : powBoundInProof_2 ≠ 0)
    (hR0Impl : x0 ^ 7 * addIdentity_62 = x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight)
    (hQ1Impl : x0 ^ 7 * powBoundInProof_2 * invPosCastPosLt = x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey)
    (hQ2Impl : x0 ^ 7 * powBoundInProof_2 * hNonnegativeEqKey_2 = x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight)
    (hM : x1 ^ 7 * prodEqMul + x2Impl ^ 7 * m1 = H * addIdentity_62) :
    (x0 ^ 7 * prodEqMul ^ 2 + hNonnegativeEqKey * (x2Impl ^ 8 * powBoundInProof_2 * invPosCastPosLt + (x0 ^ 8 - x1 ^ 8) * x0 * hNonnegativeEqKey)) / x2Impl ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + hNonnegativeEqLeMaxRight * (x1 ^ 8 * powBoundInProof_2 * hNonnegativeEqKey_2 + (x0 ^ 8 - x2Impl ^ 8) * x0 * hNonnegativeEqLeMaxRight)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - x2Impl ^ 8)) * addIdentity_62 * (x2Impl ^ 7 * hNonnegativeEqLeMaxRight - x1 ^ 7 * hNonnegativeEqKey) +
        2 * H * (prodEqMul * hNonnegativeEqKey * x1 ^ 14 - m1 * hNonnegativeEqLeMaxRight * x2Impl ^ 14)) / (x1 ^ 14 * x2Impl ^ 14) := by
  have e1 : m1 = (H * addIdentity_62 - x1 ^ 7 * prodEqMul) / x2Impl ^ 7 := by
    field_simp
    linear_combination hM
  have hMulIdentity_32 : addIdentity_62 = (x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight) / x0 ^ 7 := by
    field_simp
    linear_combination hR0Impl
  have hPermIdentity : invPosCastPosLt = (x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ1Impl
  have hPowEqLinearCombination : hNonnegativeEqKey_2 = (x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ2Impl
  subst e1
  subst hMulIdentity_32
  subst hPermIdentity
  subst hPowEqLinearCombination
  field_simp
  ring

theorem mulBoundInProof_302 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem powBoundInProof_1141 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem equivPermLeMax_4 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (_h0 : w (c 0) < maxCoordinateValuation w c) (h1 : w (c 1) = maxCoordinateValuation w c)
    (h2' : w (c 2) = maxCoordinateValuation w c) :
    maxCoordinateValuation w c * w (equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (hNeInProof 1)
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1141 w (hci i) 4
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
      simp only [maxWronskianRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    intro k
    have h : scaledMinorValuationRatio D w δ c k ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)
    have e : scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 = w (scaledDifferentialMinor D δ c k) := by
      simp only [scaledMinorValuationRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have hMonoIdentity_14 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  have hR0Impl : c 0 ^ 7 * coordinateWronskian D c 0 3 = c 1 ^ 7 * coordinateWronskian D c 1 3 + c 2 ^ 7 * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination D (c 3) * heq - c 3 * hMonoIdentity_14
  have hQ1Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 =
      c 1 * c 2 ^ 7 * coordinateWronskian D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * coordinateWronskian D c 1 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * hMonoIdentity_14
  have hQ2Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 2 =
      c 2 * c 1 ^ 7 * coordinateWronskian D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * hMonoIdentity_14
  have hM : c 1 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 0 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * hMonoIdentity_14
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have arithmeticAllDegreesForm := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at arithmeticAllDegreesForm
  have key : equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : equivPerm_8 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDifferentialMinor D δ c 1 ^ 2 + coordinateWronskian D c 2 3 *
        (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + coordinateWronskian D c 1 3 *
        (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * coordinateWronskian D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact powEqAddIdentity (c 0) (c 1) (c 2) (c 3) (scaledDifferentialMinor D δ c 1) (scaledDifferentialMinor D δ c 2) H (coordinateWronskian D c 0 1)
      (coordinateWronskian D c 0 2) (coordinateWronskian D c 0 3) (coordinateWronskian D c 1 3) (coordinateWronskian D c 2 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
      hR0Impl hQ1Impl hQ2Impl hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at arithmeticAllDegreesForm
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize hNdImpl : maxCoordinateValuation w c = N at *
  generalize argumentInProof : max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) = T at *
  generalize hNatDegreeLeN : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hNatDegreeLeN_2 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize differentiableAtInProof_33 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := hNatDegreeLeN ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 1)
  have hQ : w Q ≤ N ^ 4 := hNatDegreeLeN_2 ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 2)
  have hG : w G ≤ N ^ 4 :=
    differentiableAtInProof_33 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hc4Impl 0) (hc4Impl 3)) (hc4Impl 1)) (hc4Impl 2)
  have hYbEqLam : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((mulBoundInProof_302 w hP hQ).trans_eq (by rw [← pow_add]))
      ((mulBoundInProof_302 w hG (hc4Impl 3)).trans_eq (by rw [← pow_add]))
  generalize differentiableOnBall_3 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := arithmeticAllDegreesForm
  have boundedDegree_138 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hEquivEqBy)) hYbEqLam
  have hZImpl : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w (mulBoundInProof_302 w hP hQ) hG) (hc4Impl 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (mulBoundInProof_302 w hYbEqLam (powBoundInProof_1141 w (hc4Impl 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w hP hQ)
        (w.map_add_le (mulBoundInProof_302 w (hc4Impl 1) hQ) (mulBoundInProof_302 w (hc4Impl 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a4Impl : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w (mulBoundInProof_302 w
        (mulBoundInProof_302 w hEquivEqBy hP) hQ) (hc4Impl 1)) (hc4Impl 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a4Impl
  have hPowEqBy_788 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := powBoundInProof_1141 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            mulBoundInProof_302 w (mulBoundInProof_302 w le_rfl hr) hYbEqLam
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · exact mulBoundInProof_302 w le_rfl hZImpl
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (mulBoundInProof_302 w (mulBoundInProof_302 w hPowEqBy_788 (hplImpl 0 3))
        (w.map_sub_le (mulBoundInProof_302 w (powBoundInProof_1141 w (hci 2) 7) (hplImpl 2 3))
          (mulBoundInProof_302 w (powBoundInProof_1141 w (hci 1) 7) (hplImpl 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (mulBoundInProof_302 w (mulBoundInProof_302 w le_rfl boundedDegree_138)
        (w.map_sub_le
          (mulBoundInProof_302 w (mulBoundInProof_302 w (hmi 2) (hplImpl 1 3))
            (powBoundInProof_1141 w (hci 1) 14))
          (mulBoundInProof_302 w (mulBoundInProof_302 w (hmi 1) (hplImpl 2 3))
            (powBoundInProof_1141 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem leSupMemUnivEq_6 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ maxCoordinateValuation w c)
    (h1 : w (c 1) ≠ maxCoordinateValuation w c) : w (c 2) = maxCoordinateValuation w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ maxCoordinateValuation w c → w (c j) ^ 8 < maxCoordinateValuation w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = maxCoordinateValuation w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem addIdentity_663 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem castOfNatAddNegCancelLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem subLtOne_48 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := oneIdentity_205 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have hPowEqBy_453 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have a4Impl : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact hPowEqBy_453 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt a4Impl (hPowEqBy_453 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (hPowEqBy_453 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact hPowEqBy_453 0)

theorem powBoundInProof_1303 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := oneIdentity_205 w hζ
  have hRootNeValuation : (2 : F) ≠ 0 := two_ne_zero
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr hRootNeValuation
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := castOfNatAddNegCancelLe w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (subLtOne_48 w h2 hζ)
  have e8 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [e8] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hEquivEqBy
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have hExpBound_9 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr hw2Impl)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self hRootNeValuation]
      ring
    rw [e]
    exact w.map_sub_le hExpBound_9 hA
  have e6 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← e6, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem powBoundInProof_994 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 hNonnegativeEqKey hNonnegativeEqLeMaxRight detFinThree_30 detFinThree_34 e1 e3Impl : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (hc2Impl : w c2 ≤ N) (h13 : w hNonnegativeEqKey ≤ Q * N ^ 2) (h23 : w hNonnegativeEqLeMaxRight ≤ Q * N ^ 2)
    (h21 : w detFinThree_30 ≤ Q * N ^ 2) (h32 : w detFinThree_34 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (hExpIdentity_2 : w e3Impl ≤ w 2 * N) :
    w ((4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) +
      2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * hNonnegativeEqKey) ^ 2 -
      2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' hEquivEqBy hEquivEqBy
  have hPowEqMapPow_3 : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have htle : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans hEquivEqBy) hPowEqMapPow_3.le
  have hE2Impl : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans hEquivEqBy) (by rw [w.map_mul, hPowEqMapPow_3, mul_one]; exact hEquivEqBy)
  have hP : w (c2 * hNonnegativeEqKey) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w hNonnegativeEqKey ≤ N * (Q * N ^ 2) := mul_le_mul' hc2Impl h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (e3Impl * detFinThree_30 + e1 * detFinThree_34) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w e3Impl * w detFinThree_30 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' hExpIdentity_2 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w detFinThree_34 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (e3Impl * detFinThree_30 + e1 * detFinThree_34) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have hinImpl : w (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * hNonnegativeEqKey) ≤ 1 * (Q * N ^ 3) := mul_le_mul' htle hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' hEquivEqBy hinImpl
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' hEquivEqBy le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey)) = w 2 * w t * w M * w (c2 * hNonnegativeEqKey) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl htle) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have t3Impl : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * hNonnegativeEqKey) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht hE2Impl) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have univPiFinset : w (2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) = w 2 * w c1 * w c2 * w hNonnegativeEqKey * w hNonnegativeEqLeMaxRight := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) hc2Impl) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) t3Impl) univPiFinset

theorem equivPermIdentity_27 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (_heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = maxCoordinateValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordinateValuation w c * w (equivPerm_6 D δ (evalEqZero_3 (algebraMap K F y) 2 c) - u * equivPerm_6 D δ c) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := powBoundInProof_1303 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ aevalMvPolynomial_21 ht ⊢
  have hw := oneIdentity_205 w hζ
  have hMaxBound_2 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := hNeInProof 0
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDifferentialMinor D δ c 0) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    have h1 : scaledMinorValuationRatio D w δ c 0 ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)
    have h3 : w (scaledDifferentialMinor D δ c 0) = scaledMinorValuationRatio D w δ c 0 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [addIdentity_663] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordinateValuation w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have pairIdentity : evalEqZero_3 ζ 2 c 0 = c 0 := rfl
  have f1 : evalEqZero_3 ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : evalEqZero_3 ζ 2 c 2 = c 2 := rfl
  have f3Impl : evalEqZero_3 ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have hidImpl : equivPerm_6 D δ (evalEqZero_3 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (equivPerm_6 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [equivPerm_6, addIdentity_663, pairIdentity, f1, f2, f3Impl, coordinateWronskian, hMaxBound_2]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := powBoundInProof_994 w (maxCoordinateValuation w c) (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (hplImpl 1 3) (hplImpl 2 3) (hplImpl 2 1) (hplImpl 3 2) hmi (he 1) (he 3)
  rw [← hidImpl] at hT
  have e : equivPerm_6 D δ (evalEqZero_3 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (equivPerm_6 D δ c * c 0 ^ 7) =
      (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have h6Impl : (0 : Γ) < maxCoordinateValuation w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 inlInr)
  have e2 : maxCoordinateValuation w c * w (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) =
      w (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) * maxCoordinateValuation w c ^ 7 / maxCoordinateValuation w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 inlInr)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ h6Impl]
  calc _ ≤ w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 6) := hT
    _ = w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 6 := (mul_assoc _ _ _).symm

theorem powBoundInProof_1719 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := oneIdentity_205 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr memComplSingletonIff
  have isUnitInProof_123 : w 2 ≤ 1 := h2.le
  have haddImpl := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at haddImpl hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have matrixInProof_243 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have detMatrix : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le matrixInProof_243 this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hw2Impl)).mp (by rwa [mul_one])
  have hvImpl : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have injectiveNeSubmatrix := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, hvImpl, w.map_mul, hwi, mul_one] at injectiveNeSubmatrix
  have logLeSubmodule := haddImpl 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at logLeSubmodule
  have finitePlaceLeHeight := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at finitePlaceLeHeight
  have e4 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have b2Impl : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [e4]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le injectiveNeSubmatrix (b2Impl _ logLeSubmodule))
      (b2Impl _ (d1.trans (le_of_eq rfl)))) finitePlaceLeHeight) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hw2Impl)).mp h4
  have hMap_4 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at hMap_4
  have hMap_6 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at hMap_6
  have hz4Impl : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [hz4Impl] at hMap_6
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le hMap_6 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem addIdentity_1184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedCoordinateMinor D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]
  rfl

theorem equivPermIdentity_44 (_hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < maxCoordinateValuation w c)
    (h2' : w (c 2) = maxCoordinateValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordinateValuation w c * w (equivPerm_8 D δ (evalEqZero_3 (algebraMap K F y) 2 c) - u * equivPerm_8 D δ c) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ aevalMvPolynomial_21 ⊢
  have hInfinitePlaceIdentity_3 := oneIdentity_205 w hζ
  have hMaxBound_2 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hInfinitePlaceIdentity_3, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (hNeInProof 2)
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm2Impl : w (scaledDifferentialMinor D δ c 2) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    have h1 : scaledMinorValuationRatio D w δ c 2 ≤ maxScaledMinorRatio D w δ c :=
      Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 2)
    have h3 : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordinateValuation w c := by
    intro i
    have := hmul ζ (c i)
    rw [hInfinitePlaceIdentity_3, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := powBoundInProof_1719 w δ hap h2 memComplSingletonIff hζ
  have isUnitInProof_123 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2Impl := hc 2
  have hc3 := hc 3
  have hPowBound_103 := hP 1 3
  have hnnInProof_3 := hP 0 3
  have hIsIntegralEqBy_8 := hP 0 1
  have he1 := he 1
  have hExpIdentity_2 := he 3
  have hfam : evalEqZero_3 ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [hfam]
  have b0Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have b1Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have b2Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have b3Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have hPowIdentity_267 : coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * coordinateWronskian D c 1 3) := by
    simp only [coordinateWronskian, b1Impl, b3Impl, hMaxBound_2]; ring
  have hPowIdentity_225 : coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * coordinateWronskian D c 0 3 := by
    simp only [coordinateWronskian, b0Impl, b1Impl, hMaxBound_2]; ring
  have hbe : eighthPowerDifference ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [eighthPowerDifference, b0Impl, b1Impl]; linear_combination heq - c 3 ^ 8 * hζ
  have hPowIdentity_218 : c 3 * coordinateWronskian D c 0 1 = c 1 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 1 3 := by
    simp only [coordinateWronskian]; ring
  have hPowEqBy_254 : scaledDifferentialMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ c 2) + ζ ^ 4 * c 0 * coordinateWronskian D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [scaledDifferentialMinor, addIdentity_1184, Function.comp_apply, coordinateWronskian, b0Impl, b1Impl, b3Impl, hMaxBound_2]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : equivPerm_8 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * scaledDifferentialMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + eighthPowerDifference ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * coordinateWronskian D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, hPowIdentity_267, hPowIdentity_225, hbe, hPowEqBy_254]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, hInfinitePlaceIdentity_3, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1)
          ≤ 1 * (w 2 * maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, hInfinitePlaceIdentity_3, one_pow, one_mul]
      calc w (c 0) * w (coordinateWronskian D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(scaledDifferentialMinor D δ c 2) + ζ ^ 4 * c 0 * coordinateWronskian D c 1 3) ≤
      max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact hm2Impl) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, one_mul]
    calc w (c 0) * w (coordinateWronskian D c 1 3) ≤ maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) := by
          gcongr
      _ = max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize coordinateWronskian D c 1 3 = hMulIdentity_33 at hPowBound_103 hPowIdentity_218 hA ⊢
  generalize coordinateWronskian D c 0 3 = detFinThree_40 at hnnInProof_3 hPowIdentity_218 ⊢
  generalize coordinateWronskian D c 0 1 = hMulEqBy_41 at hIsIntegralEqBy_8 hPowIdentity_218 ⊢
  generalize scaledDifferentialMinor D δ c 2 = prodEqMul at hm2Impl hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul +
      2 * ζ ^ 2 * (-prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33) * E + E ^ 2) -
      2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul +
      2 * ζ ^ 2 * (-prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33) * E + E ^ 2) -
      2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 14)]
    generalize max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) = M at hPowBound_103 hnnInProof_3 hIsIntegralEqBy_8 hm2Impl hA hE ⊢
    generalize maxCoordinateValuation w c = N at hc0 hc1 hc2Impl hc3 hPowBound_103 hnnInProof_3 hIsIntegralEqBy_8 hm2Impl hA hE ⊢
    generalize -prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33 = A at hA ⊢
    have hNBound_4 : w (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * hMulIdentity_33 * prodEqMul) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w hMulIdentity_33 * w prodEqMul ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t3Impl : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) t3Impl
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * detFinThree_40) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have primrecGtUnpair : w (c 3 ^ 8 * c 0 * hMulIdentity_33) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, mul_one]
        calc w 2 * w hMulIdentity_33 * w (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 primrecGtUnpair
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl hNBound_4
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * hMulIdentity_33 * prodEqMul + ζ ^ 4 * c 0 ^ 9 * hMulIdentity_33 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * hMulIdentity_33 ^ 2) * heq + (-ζ ^ 4 * hMulIdentity_33 * c 2 ^ 8) * hPowIdentity_218

theorem matrixEqMul_101 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem succAboveIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a b k = b (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  have h := matrixEqMul_101 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold deletedCoordinateMinor
  rw [h]
  simp only [coordinateWronskian]

theorem powBoundInProof_1211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (η • c) k - η ^ 3 * scaledDifferentialMinor D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : scaledDifferentialMinor D δ (η • c) k - η ^ 3 * scaledDifferentialMinor D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaledDifferentialMinor, succAboveIdentity_9, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, coordinateWronskian,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powLeMax_65 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem mulLeT_5 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem powIdentity_1058 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (η • c) i j = η ^ 2 * coordinateWronskian D c i j := by
  simp only [coordinateWronskian, Pi.smul_apply, smul_eq_mul, D.leibniz, hD]
  ring

theorem equivPermLeMax_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (η : F) (hη : w η = 1) (hValueNonneg_21 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (inlInr : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P * N ^ 2) (hJImpl : w (scaledDifferentialMinor D δ c 0) ≤ J * N ^ 3) :
    N * w (equivPerm_6 D δ (η • c) - η⁻¹ * equivPerm_6 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := powBoundInProof_1211 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, heImpl⟩ : ∃ e, e = scaledDifferentialMinor D δ (η • c) 0 - η ^ 3 * scaledDifferentialMinor D δ c 0 := ⟨_, rfl⟩
  rw [← heImpl] at he
  have hm : scaledDifferentialMinor D δ (η • c) 0 = η ^ 3 * scaledDifferentialMinor D δ c 0 + e := by rw [heImpl]; ring
  have hidImpl : (equivPerm_6 D δ (η • c) - η⁻¹ * equivPerm_6 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * scaledDifferentialMinor D δ c 0 * e + e ^ 2 := by
    unfold equivPerm_6
    rw [hm]
    simp only [powIdentity_1058 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hvImpl := congrArg w hidImpl
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at hvImpl
  have hb := powLeMax_65 w h2 η (scaledDifferentialMinor D δ c 0) e hη N P J hJImpl he
  rw [← hvImpl] at hb
  exact mulLeT_5 7 6 rfl inlInr hb

theorem equivPermLeMax_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (η : F) (hη : w η = 1) (hValueNonneg_21 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (inlInr : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (hc2Impl : c 2 ≠ 0)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P * N ^ 2) (hJImpl : w (scaledDifferentialMinor D δ c 2) ≤ J * N ^ 3) :
    N * w (equivPerm_8 D δ (η • c) - η⁻¹ * equivPerm_8 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := powBoundInProof_1211 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, heImpl⟩ : ∃ e, e = scaledDifferentialMinor D δ (η • c) 2 - η ^ 3 * scaledDifferentialMinor D δ c 2 := ⟨_, rfl⟩
  rw [← heImpl] at he
  have hm : scaledDifferentialMinor D δ (η • c) 2 = η ^ 3 * scaledDifferentialMinor D δ c 2 + e := by rw [heImpl]; ring
  have hidImpl : (equivPerm_8 D δ (η • c) - η⁻¹ * equivPerm_8 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * scaledDifferentialMinor D δ c 2 * e + e ^ 2) := by
    unfold equivPerm_8 eighthPowerDifference
    rw [hm]
    simp only [powIdentity_1058 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hvImpl := congrArg w hidImpl
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at hvImpl
  have hb := powLeMax_65 w h2 η (scaledDifferentialMinor D δ c 2) e hη N P J hJImpl he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * scaledDifferentialMinor D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← hvImpl] at hb'
  exact mulLeT_5 14 13 rfl inlInr hb'

theorem maxIdentity_75 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push Not at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push Not at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem maxIdentity_222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ maxCoordinateValuation w b → w (b 2) ≠ maxCoordinateValuation w b → w (b 1) = maxCoordinateValuation w b) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hAlgebraMapEqMapPow_2 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := oneIdentity_205 w hAlgebraMapEqMapPow_2
  have hValueNonneg_21 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : maxCoordinateValuation w (algebraMap K F y • b) = maxCoordinateValuation w b := by simp only [maxCoordinateValuation, hw]
  have inlInr : maxCoordinateValuation w b ≠ 0 := (valuePos_253 w b (hNeInProof 0)).ne'
  have hN : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have hJImpl : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)
    have e : w (scaledDifferentialMinor D δ b k) = scaledMinorValuationRatio D w δ b k * maxCoordinateValuation w b ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold derivativeInProof_2
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact maxIdentity_75 w _ _ _ _ _ hu
      (equivPermLeMax_19 D w δ h2' hap _ hη hValueNonneg_21 hD b _ _ _ inlInr hN h0 (hNeInProof 0) hP (hJImpl 0))
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hc2Impl : w (b 2) = maxCoordinateValuation w b
    · rw [ite_eq_left hc2Impl, ite_eq_left hc2Impl]
      exact maxIdentity_75 w _ _ _ _ _ hu
        (equivPermLeMax_8 D w δ h2' hap _ hη hValueNonneg_21 hD b _ _ _ inlInr hN hc2Impl (hNeInProof 2) hP (hJImpl 2))
    · rw [ite_eq_right hc2Impl, ite_eq_right hc2Impl]
      have hb1 := h1 h0 hc2Impl
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ maxCoordinateValuation w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (coordinateWronskian D ![b 0, b 2, b 1, b 3] i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
        intro i j
        simp only [coordinateWronskian, hs']
        exact hP _ _
      have hsmImpl : scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDifferentialMinor D δ b 1 := by
        simp only [scaledDifferentialMinor, succAboveIdentity_9]
        rfl
      exact maxIdentity_75 w _ _ _ _ _ hu
        (equivPermLeMax_8 D w δ h2' hap _ hη hValueNonneg_21 hD _ _ _ _ inlInr hsN hb1 (hNeInProof 1) hsP
          (hsmImpl ▸ hJImpl 1))

theorem maxIdentity_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  refine maxIdentity_222 D w δ h2 hap b hNeInProof y hy fun h0 hc2Impl => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : maxCoordinateValuation w ![b 0, b 2, b 1, b 3] = maxCoordinateValuation w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := leSupMemUnivEq_6 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact hc2Impl)
  rw [hsA] at hc
  exact hc

theorem maxIdentity_186 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) :=
  maxIdentity_120 D w δ h2 hap b hNeInProof y hy heq

theorem univIdentity_103 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem unfoldUnivIdentityEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (scaledDifferentialMinor D δ c' k) = w (scaledDifferentialMinor D δ c (p k))) :
    maxCoordinateValuation w c' = maxCoordinateValuation w c ∧ maxWronskianRatio D w c' = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c' = maxScaledMinorRatio D w δ c := by
  have hN : maxCoordinateValuation w c' = maxCoordinateValuation w c := by
    unfold maxCoordinateValuation
    exact univIdentity_103 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hN]
    congr 1
    exact univIdentity_103 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [coordinateWronskian, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [coordinateWronskian, hc, hi, hj]⟩)
  · unfold maxScaledMinorRatio
    exact univIdentity_103 _ _ (fun k => ⟨p k, by simp only [scaledMinorValuationRatio, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [scaledMinorValuationRatio, hm, hN]⟩)

theorem finCasesDoneEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    (maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c ∧ maxWronskianRatio D w ![c 0, c 2, c 1, c 3] = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ ![c 0, c 2, c 1, c 3] = maxScaledMinorRatio D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> rw [← Valuation.map_neg] <;> congr 1 <;>
        simp [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> congr 1 <;>
        simp [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> rw [← Valuation.map_neg] <;> congr 1 <;>
        simp [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine unfoldUnivIdentityEq_4 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k
    · rw [← Valuation.map_neg]; congr 1
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
      ring
    · rfl
    · rfl
    · rw [← Valuation.map_neg]; congr 1
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
      ring

theorem oneStrictBound_101 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem subLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := oneIdentity_205 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have a4Impl : w (ζ ^ 4 + 1) < 1 := oneStrictBound_101 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := oneStrictBound_101 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt a4Impl (e2 2))
  exact oneStrictBound_101 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem mapNegMapOneLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have memComplSingletonIff_2 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have a4Impl := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 a4Impl
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans memComplSingletonIff_2)
    (a4Impl.trans memComplSingletonIff_2)) le_rfl) a2) a1

theorem mulLeOne_35 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := oneIdentity_205 w hζ
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have hR2Impl := (hR K F w δ h2 hap).2 ζ (subLtOne_8 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at hR2Impl
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr hw2Impl)]; exact mapNegMapOneLe w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have hcomapImpl : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have submoduleMatrix_8 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have hC3 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := hR2Impl.trans (max_le hcomapImpl (max_le submoduleMatrix_8 hC3))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem mulBoundInProof_349 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_205 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have hOneBound_37 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' hOneBound_37 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem addLeMax_34 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem maxBound_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hNeInProof : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) k) ≤
      max (w (scaledDifferentialMinor D δ c k')) (maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2)) := by
  have h1 := oneIdentity_205 w hζ
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have hN2 : maxCoordinateValuation w c ^ 2 ≠ 0 := pow_ne_zero 2 (valuePos_253 w c hNeInProof).ne'
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact hplImpl i j
  have hznImpl : ∀ i j, w (-(ζ * coordinateWronskian D c i j)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hplImpl i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ maxCoordinateValuation w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ maxCoordinateValuation w c := by rw [w.map_zero]; exact zero_le
  have h00Impl : w (0 : F) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 0 = (-ζ ^ 2) * scaledDifferentialMinor D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * coordinateWronskian D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * coordinateWronskian D c 3 2) := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 1 = (-ζ) * scaledDifferentialMinor D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * coordinateWronskian D c 0 2 + 0 * 0 := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu1 (hG 1) (hplImpl 0 2) h0 h00Impl)
  · refine ⟨2, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 2 = (-ζ ^ 2) * scaledDifferentialMinor D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * coordinateWronskian D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * coordinateWronskian D c 0 3) := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu2 (hG 3) (hznImpl 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 3 = (-ζ) * scaledDifferentialMinor D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-coordinateWronskian D c 0 2) + 0 * 0 := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu1 (hG 3) (hn 0 2) h0 h00Impl)

theorem algebraMapEqMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    maxCoordinateValuation w (evalEqZero_3 (algebraMap K F y) 2 c) = maxCoordinateValuation w c ∧
      max (maxWronskianRatio D w (evalEqZero_3 (algebraMap K F y) 2 c)) (maxScaledMinorRatio D w δ (evalEqZero_3 (algebraMap K F y) 2 c)) ≤
        max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : evalEqZero_3 (algebraMap K F y) 2 c = subMemSubmodule c (algebraMap K F y) (2, false) := by
    simp [subMemSubmodule, resultantIffRoots]
  have hN : maxCoordinateValuation w (evalEqZero_3 (algebraMap K F y) 2 c) = maxCoordinateValuation w c := by
    rw [hch]; exact unfoldLeAntisymmEq_37 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, unfoldOneIdentityEq D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := mulLeOne_35 hR K w δ h2 hap hζ
  have hpos := valuePos_253 w c (hNeInProof 0)
  have hp3 : 0 < maxCoordinateValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    maxBound_121 D w δ c (hNeInProof 0) hζ hD (mulBoundInProof_349 w δ h2 hap hζ h4) k
  unfold scaledMinorValuationRatio
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : scaledMinorValuationRatio D w δ c k' ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k')
    unfold scaledMinorValuationRatio at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have e3Impl : maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e3Impl]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem iffMapPowPowLtPowLeft {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro hxNImpl
    by_contra minpolyInProof_4
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, hxNImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy minpolyInProof_4) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, hxNImpl] at h
    exact lt_irrefl _ h
  · intro minpolyInProof_4
    by_contra hxNImpl
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, minpolyInProof_4]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hxNImpl) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, minpolyInProof_4] at h
    exact lt_irrefl _ h

theorem oneStrictBound_129 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (detFinThree_6 q 0)) < maxCoordinateValuation w a) (h1 : w (a (detFinThree_6 q 1)) < maxCoordinateValuation w a) :
    firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 := by
  unfold firstPairValuationRatio
  rw [div_lt_one₀ (valuePos_253 w _ (valueNeZero_371 a hζ ha q 0)), max_lt_iff,
    unfoldOneIdentityEq_2 w a hζ, unfoldOneIdentityEq_2 w a hζ, unfoldLeAntisymmEq_37 w a hζ]
  exact ⟨h0, h1⟩

theorem equivPermEqPow_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (s : Bool) :
    eighthPowerDifference (subMemSubmodule a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, eighthPowerDifference]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, eighthPowerDifference]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem notLeSupMemUniv_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (s : Bool) (hq : ToMultisetCondition D w δ (subMemSubmodule a ζ (2, s))) (k : Fin 4) :
    ¬ (w (equivPermLam k a 0) ≠ maxCoordinateValuation w a ∧ w (equivPermLam k a 2) ≠ maxCoordinateValuation w a) := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨mvPolynomialInProof, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : maxCoordinateValuation w a = w (a mvPolynomialInProof) := hk
  have key : ¬ (w (a 0) ≠ maxCoordinateValuation w a ∧ w (a 2) ≠ maxCoordinateValuation w a) ∧
      ¬ (w (a 1) ≠ maxCoordinateValuation w a ∧ w (a 3) ≠ maxCoordinateValuation w a) := by
    unfold ToMultisetCondition at hq
    split_ifs at hq with hem
    · have hNeInProof : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ firstPairValuationRatio w (subMemSubmodule a ζ c) < 1 :=
        fun c hc h => hc (qIdentity_28 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact hNeInProof (1, false) (by cases s <;> decide)
          (oneStrictBound_129 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact hNeInProof (1, true) (by cases s <;> decide)
          (oneStrictBound_129 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := valuePos_253 w _ (valueNeZero_371 a hζ hs.ne (2, s) 0)
      unfold eighthPowerGapRatio at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), equivPermEqPow_16 a hζ hs s,
        unfoldLeAntisymmEq_37 w a hζ] at hnb
      have hSpanGtDerivation : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordinateValuation w a ^ 8 := by rw [← hs.eq]; exact hnb
      have hMulIdentity_32 := iffMapPowPowLtPowLeft w _ _ _ (hle 0) (hle 3) hnb
      have e12Impl := iffMapPowPowLtPowLeft w _ _ _ (hle 1) (hle 2) hSpanGtDerivation
      have hallImpl : ¬ (w (a 0) ≠ maxCoordinateValuation w a ∧ w (a 1) ≠ maxCoordinateValuation w a ∧ w (a 2) ≠ maxCoordinateValuation w a ∧
          w (a 3) ≠ maxCoordinateValuation w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases mvPolynomialInProof
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact hallImpl ⟨h0, fun h => h2 (e12Impl.mp h), h2, fun h => h0 (hMulIdentity_32.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact hallImpl ⟨fun h => h3 (hMulIdentity_32.mp h), h1, fun h => h1 (e12Impl.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [equivPermLam] using hA, by simpa [equivPermLam] using hB⟩
  · exact key.2 ⟨by simpa [equivPermLam] using hA, by simpa [equivPermLam] using hB⟩
  · exact key.1 ⟨by simpa [equivPermLam, existsFrameFlat] using hB, by simpa [equivPermLam, existsFrameFlat] using hA⟩
  · exact key.2 ⟨by simpa [equivPermLam] using hB, by simpa [equivPermLam] using hA⟩

theorem maxIdentity_73 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push Not at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push Not at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem maxIdentity_215 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem maxIdentity_101 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem maxIdentity_254 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : logLeNatAbs E ≤ logLeNatAbs c) :
    logLeNatAbs (max x c) = logLeNatAbs (max y c) := by
  have key : ∀ t : Γ, t ≤ E → logLeNatAbs (max t c) = logLeNatAbs c := fun t ht => by
    by_cases ht0Impl : t = 0
    · rw [ht0Impl, max_eq_right zero_le]
    · rw [maxIdentity_21 ht0Impl hc]
      exact max_eq_right (le_trans (negLeNegIffLogLeLogLe ht0Impl ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem powIdentity_694 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
    first | linear_combination heq | linear_combination -heq

theorem valueNeZero_476 {F : Type} [Field F] (a : Fin 4 → F) (hNeInProof : ∀ j, a j ≠ 0)
    (k j : Fin 4) : equivPermLam k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat, hNeInProof]

theorem detFinThreeEq_3 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    evalEqZero_3 ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [evalEqZero_3]

theorem finCasesEq_30 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (evalEqZero_3 ζ 1 a) = evalEqZero_3 ζ 1 (equivPermLam (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [equivPermLam, evalEqZero_3, existsFrameFlat]

theorem finCasesEq_22 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    equivPermLam 0 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 (equivPermLam 0 a) ∧
    equivPermLam 1 (evalEqZero_3 ζ 2 a) = ζ • evalEqZero_3 ζ⁻¹ 2 (equivPermLam 3 a) ∧
    equivPermLam 2 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 (equivPermLam 2 a) ∧
    equivPermLam 3 (evalEqZero_3 ζ 2 a) = ζ • evalEqZero_3 ζ⁻¹ 2 (equivPermLam 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [equivPermLam, evalEqZero_3, existsFrameFlat, hζ]

theorem cIdentity_59 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem maxIdentity_85 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) :
    max (derivativeInProof_2 D w δ (evalEqZero_3 ζ 1 c)) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  rw [detFinThreeEq_3]
  have hnA := (finCasesDoneEq D w δ c).2.1
  unfold derivativeInProof_2
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, cIdentity_59]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · rw [ite_eq_left h0, ite_eq_left h0, equivPermIdentity_49]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : w (c 1) = maxCoordinateValuation w c
    · rw [ite_eq_left h1]
      by_cases h2InProof_4 : w (c 2) = maxCoordinateValuation w c
      · rw [ite_eq_left h2InProof_4]
        have hb := equivPermLeMax_4 hR D w δ h2 hap c heq hNeInProof
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 h2InProof_4
        refine maxIdentity_73 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [ite_eq_right h2InProof_4]
    · rw [ite_eq_right h1, ite_eq_left (leSupMemUnivEq_6 w c heq h0 h1)]

theorem maxIdentity_231 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordinateValuation w c ∧ w (c 2) ≠ maxCoordinateValuation w c)) :
    max (derivativeInProof_2 D w δ (evalEqZero_3 (algebraMap K F y) 2 c)) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := algebraMapEqMax_2 hR D w δ h2 hap c hNeInProof y hy
  have hb0Impl : evalEqZero_3 (algebraMap K F y) 2 c 0 = c 0 := by simp [evalEqZero_3]
  have hb2 : evalEqZero_3 (algebraMap K F y) 2 c 2 = c 2 := by simp [evalEqZero_3]
  unfold derivativeInProof_2
  rw [hnA, hb0Impl, hb2]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · rw [ite_eq_left h0, ite_eq_left h0]
    obtain ⟨u, hu, hb⟩ := equivPermIdentity_27 hR D w δ h2 hap c heq hNeInProof y hy h0
    exact maxIdentity_73 w _ _ _ _ u hu hb
  · have h2InProof_4 : w (c 2) = maxCoordinateValuation w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h2InProof_4, ite_eq_left h2InProof_4]
    obtain ⟨u, hu, hb⟩ := equivPermIdentity_44 hR D w δ h2 hap c heq hNeInProof y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h2InProof_4
    exact maxIdentity_73 w _ _ _ _ u hu hb

theorem maxIdentity_286 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordinateValuation w c ∧ w (c 2) ≠ maxCoordinateValuation w c)) :
    max (derivativeInProof_2 D w δ (algebraMap K F y' • evalEqZero_3 (algebraMap K F y) 2 c))
        (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  have complexInProof_10 : ∀ j, evalEqZero_3 (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [evalEqZero_3, hNeInProof, hy0]
  have hbeqImpl : evalEqZero_3 (algebraMap K F y) 2 c 0 ^ 8 + evalEqZero_3 (algebraMap K F y) 2 c 3 ^ 8 =
      evalEqZero_3 (algebraMap K F y) 2 c 1 ^ 8 + evalEqZero_3 (algebraMap K F y) 2 c 2 ^ 8 := by
    have hAlgebraMapEqMapPow : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : evalEqZero_3 (algebraMap K F y) 2 c 0 = c 0 := by simp [evalEqZero_3]
    have e1 : evalEqZero_3 (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [evalEqZero_3]
    have e2 : evalEqZero_3 (algebraMap K F y) 2 c 2 = c 2 := by simp [evalEqZero_3]
    have e3Impl : evalEqZero_3 (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [evalEqZero_3]
    rw [e0, e1, e2, e3Impl]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * hAlgebraMapEqMapPow
  have hF := maxIdentity_186 D w δ h2 hap _ complexInProof_10 y' hy' hbeqImpl
  have hle := (algebraMapEqMax_2 hR D w δ h2 hap c hNeInProof y hy).2
  have hF' := maxIdentity_215 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact maxIdentity_231 hR D w δ h2 hap c heq hNeInProof y hy hx

theorem succAboveIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  unfold deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem subEqMul_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a b k - deletedCoordinateMinor D a b' k = deletedCoordinateMinor D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [succAboveIdentity_5, succAboveIdentity_5, succAboveIdentity_5]
  unfold coordinateWronskian
  ring

theorem univBound_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (deletedCoordinateMinor D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  rw [succAboveIdentity_5]
  have hp : ∀ i j, w (coordinateWronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * coordinateWronskian D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem maxIdentity_163 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem maxIdentity_197 (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]
end submoduleInProof_397
end Arithmetic.FourTermEighthPowers
end
end
