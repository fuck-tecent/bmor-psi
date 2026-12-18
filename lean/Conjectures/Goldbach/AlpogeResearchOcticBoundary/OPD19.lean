import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD18

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.WithZeroMap2 -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_378

theorem bIdentity_32 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext j
  fin_cases j <;> rfl

theorem bIdentityEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    subMemSubmodule a ζ (i, !s) = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s <;> simp [subMemSubmodule, resultantIffRoots, bIdentity_32]

theorem unfoldLeAntisymmEq_34 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 1)

theorem oneIdentity_218 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : firstPairValuationRatio (S.w d) b = 1) : firstPairValuationRatio S.finsuppStrictBound b = 1 := by
  rw [← unfoldMapDivEq_2 S d, h, map_one]

theorem unfoldMatrixEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 = deletedCoordinateMinor D c (δ ∘ c) 2 := by
  unfold deletedCoordinateMinor
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

def lamInProof_60 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def symbolInProof_2 {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def symbolLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def lamSymbolLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * equivPerm_6 D δ (existsFrameFlat c) / 2 - lamInProof_60 D c * symbolLam D δ c ^ 2 - lamInProof_63 D c / 2

def PrimrecSuccCondition_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  SubMatrixRelEqCases D c ∧ X ≠ 0 ∧ primrecSucc X = 0 ∧ ToMultisetCondition D S.finsuppStrictBound S.δ0 c ∧ S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) ∧
    S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c ∧ S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ eighthPowerGapRatio S.finsuppStrictBound c = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8 ∧
    X = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ∧ S.finsuppStrictBound (essFiniteTypeEqTrdeg D c) = X ∧
    pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * X ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 c) < X

namespace lamLtAlgebraMap_2

theorem leSupMemUnivEq_7 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  have h2 : w (c 2) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with l2Impl | e2
  · exfalso
    have e3Impl : w (c 3) = maxCoordinateValuation w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt l2Impl)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, e3Impl]
      exact pow_lt_pow_left₀ l2Impl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, e3Impl] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with expLeNorm | e3Impl
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ expLeNorm zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact e3Impl


theorem linearCombinationLeSupLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hR : ToMultisetCondition D w δ c) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c ∧ firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ firstPairValuationRatio w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < maxCoordinateValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have hkeyImpl : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · unfold firstPairValuationRatio at hem
      rw [div_lt_one₀ hN] at hem
      have analyticAtInProof : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (maxCoordinateValuation w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : maxCoordinateValuation w c < maxCoordinateValuation w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact analyticAtInProof
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ analyticAtInProof zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold firstPairValuationRatio at hA
      rw [unfoldLeAntisymmEq_34, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, e3Impl⟩ := leSupMemUnivEq_7 w c hkeyImpl.1 hkeyImpl.2
  refine ⟨e2, e3Impl, ?_, ?_⟩
  · unfold firstPairValuationRatio
    rw [unfoldLeAntisymmEq_34]
    show max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c = 1
    rw [hkeyImpl.1, div_self hN.ne']
  · unfold firstPairValuationRatio
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem addIdentity_865 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem addIdentity_986 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat c) i j = coordinateWronskian D c (i + 2) (j + 2) := by
  simp only [coordinateWronskian, addIdentity_865]

theorem addEqI_2 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem unfoldLeAntisymmEq_43 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_34]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [addIdentity_986]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (q.1 + 2) (q.2 + 2) := by
      rw [addIdentity_986, addEqI_2, addEqI_2]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem nonnegativeIdentity_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat c) = pairedWronskianRatio D w c := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_34]
  show max (w (coordinateWronskian D c 2 3)) (w (coordinateWronskian D c 0 1)) / _ = _
  rw [max_comm]

theorem unfoldEquivPermEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c := by
  unfold eighthPowerGapRatio
  rw [unfoldLeAntisymmEq_34]
  have hb : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem addIdentity_856 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) k = deletedCoordinateMinor D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold deletedCoordinateMinor
    simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
    ring

theorem addIdentity_705 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    scaledMinorValuationRatio D w δ (existsFrameFlat c) k = scaledMinorValuationRatio D w δ c (k + 2) := by
  unfold scaledMinorValuationRatio scaledDifferentialMinor
  rw [addIdentity_856, unfoldLeAntisymmEq_34]

theorem unfoldLeAntisymmEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat c) = maxScaledMinorRatio D w δ c := by
  unfold maxScaledMinorRatio
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [addIdentity_705]
    exact Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← addEqI_2 k, ← addIdentity_705]
    exact Finset.le_sup (f := scaledMinorValuationRatio D w δ (existsFrameFlat c)) (Finset.mem_univ _)

theorem ltIrreflUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hR : ToMultisetCondition D w δ c) (h1 : firstPairValuationRatio w c = 1) :
    ToMultisetCondition D w δ (existsFrameFlat c) ∧ maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
  have hep := unfoldLeAntisymmEq_43 D w c
  have hn1 : ¬ firstPairValuationRatio w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold ToMultisetCondition at hR
  rw [ite_eq_right hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold ToMultisetCondition
  rw [ite_eq_right (by rw [ha]; exact lt_irrefl 1), bIdentity_32, hep,
    unfoldEquivPermEq_2 D w c hs, nonnegativeIdentity_23, unfoldLeAntisymmEq_9]
  exact ⟨h1, hb, hnn, hj⟩

theorem lamLtMul_4 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : ToMultisetCondition D w δ c)
    (hZImpl : maxNonnegative_3 D w δ c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D w δ c ≤ w 2 * X)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    w (lamInProof_63 D c) ≤ w 2 * X ∧ w (lamInProof_67 D c) ≤ w 2 * X ∧
      (firstPairValuationRatio w c < 1 → w (lamInProof_63 D c) < w 2 * X) := by
  obtain ⟨hc2Impl, hc3, -, hle1⟩ := linearCombinationLeSupLe D w δ c hs hR
  have hNeInProof := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hA0Impl : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hOneBound_37 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : firstPairValuationRatio w c ≠ 0 := by
    unfold firstPairValuationRatio
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) hA0Impl
  have hP : ∀ i j, w (coordinateWronskian D c i j) / maxCoordinateValuation w c ^ 2 ≤ maxWronskianRatio D w c := fun i j => by
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : maxWronskianRatio D w c ≠ 0 := by
    have h01Impl : w (coordinateWronskian D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero h01Impl (pow_ne_zero _ hA0Impl))) (hP 0 1))
  have hpd : weightedWronskianRatio D w c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) algebraMapInProof_156
  have hnb : eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold weightedWronskianRatio at hpd
    rw [max_eq_left h.le] at hpd
    rw [hOneBound_37] at h
    have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) =
        maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c / firstPairValuationRatio w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * firstPairValuationRatio w c ^ 4 =
        maxWronskianRatio D w c ^ 4 * (w 2 ^ 2 * firstPairValuationRatio w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have hValuationIdentity_22 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [hOneBound_37]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold eighthPowerDifference
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
      unfold eighthPowerGapRatio firstPairValuationRatio
      rw [hb, div_pow]
    exact absurd this (ne_of_lt hValuationIdentity_22)
  have hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_mul_cancel₀ _ hA0Impl]
  have hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := h01Impl.trans hc1
  have integerInProof_16 : pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X := by
    have e : maxNonnegativeNonnegative D w δ c = pairedWronskianRatio D w c * maxWronskianRatio D w c := by
      unfold maxNonnegativeNonnegative
      simp only [algebraMapInProof_156, ite_true]
    rw [← e]
    exact hN
  have hPowEqOneLePow_13 : w (coordinateWronskian D c 1 0) / maxCoordinateValuation w c ^ 2 ≤ pairedWronskianRatio D w c := by
    have e : coordinateWronskian D c 1 0 = -(coordinateWronskian D c 0 1) := by
      unfold coordinateWronskian
      ring
    unfold pairedWronskianRatio
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (lamInProof_63 D c) ≤ w 2 * X * firstPairValuationRatio w c := by
    have e : w (lamInProof_63 D c) =
        w (coordinateWronskian D c 3 1) / maxCoordinateValuation w c ^ 2 * (w (coordinateWronskian D c 1 0) / maxCoordinateValuation w c ^ 2) * firstPairValuationRatio w c := by
      simp only [lamInProof_63, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ integerInProof_16) le_rfl
    rw [mul_comm (pairedWronskianRatio D w c)]
    exact mul_le_mul' (hP 3 1) hPowEqOneLePow_13
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hw2Impl hX)
  have hValuationIdentity_11 : w (lamInProof_63 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le hle1)
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) ≤ X := by
    have hbe : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
      unfold eighthPowerGapRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hA0Impl)]
    have e : w (essFiniteTypeEqTrdeg D c) =
        (w (coordinateWronskian D c 3 1) / maxCoordinateValuation w c ^ 2) ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6)) := by
      simp only [essFiniteTypeEqTrdeg, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (essFiniteTypeEqTrdeg D c) ≤ maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have epsilonMulVecMulVec : weightedWronskianRatio D w c = (maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6))) ^ 2 := by
      unfold weightedWronskianRatio
      rw [max_eq_right hnb, hOneBound_37]
      field_simp
    have hz : weightedWronskianRatio D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
    rw [epsilonMulVecMulVec] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨hValuationIdentity_11, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := lamEqMul_4 D c hNeInProof hs.eq
  have e : lamInProof_67 D c = 2 * essFiniteTypeEqTrdeg D c + lamInProof_63 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hValuationIdentity_11)
  rw [map_mul]
  exact mul_le_mul' le_rfl evalIdentity_27

theorem lamEqPow_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    lamInProof_60 D c * symbolInProof_2 c =
      (c 1 / c 3 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold lamInProof_60 symbolInProof_2 lam
  field_simp

theorem equivPermEqPow_3 {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    eighthPowerDifference c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold eighthPowerDifference
  field_simp
  ring

theorem lamLeX {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (_h2 : w 2 < 1) (hR : ToMultisetCondition D w δ c) (hb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8)
    (hZImpl : maxNonnegative_3 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 < maxNonnegative_3 D w δ c) :
    w (lamInProof_60 D c * symbolInProof_2 c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := linearCombinationLeSupLe D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : eighthPowerGapRatio w c = w (eighthPowerDifference c) / w (c 3) ^ 8 := by unfold eighthPowerGapRatio; rw [← hc3]
  have symbolInProof_4 : firstPairValuationRatio w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold firstPairValuationRatio; rw [← hc3]
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    refine lt_irrefl (eighthPowerGapRatio w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', symbolInProof_4, div_pow]
    congr 1
    unfold eighthPowerDifference
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by rw [symbolInProof_4, h01Impl, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, hZIdentity⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : eighthPowerGapRatio w c = w Y * w Z * firstPairValuationRatio w c ^ 8 := by
    have e := congrArg w (equivPermEqPow_3 c h1 h3)
    rw [← hY, ← hZIdentity] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (lamInProof_60 D c * symbolInProof_2 c) =
      (firstPairValuationRatio w c * w (coordinateWronskian D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [lamEqPow_6 D c h1 h3 ofMulPow_2, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ hZImpl
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (lamInProof_60 D c * symbolInProof_2 c) ≤
        w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [hZIdentity, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = eighthPowerGapRatio w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have hY0Impl : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have hEquivPermEqPow_4 : eighthPowerGapRatio w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * (w Y * w Y * firstPairValuationRatio w c ^ 4) := by
      unfold weightedWronskianRatio
      rw [hmax, mul_div_assoc, hEquivPermEqPow_4, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (lamInProof_60 D c * symbolInProof_2 c) ^ 2 =
        w (coordinateWronskian D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * firstPairValuationRatio w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold maxNonnegative_3
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem symbolEqMul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * coordinateWronskian D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          coordinateWronskian D c 1 0 := by
  unfold deletedCoordinateMinor symbol coordinateWronskian
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem symbolLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (coordinateWronskian D c 3 1)) (w (c 3) * w (coordinateWronskian D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [symbolEqMul D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (coordinateWronskian D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (coordinateWronskian D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (coordinateWronskian D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (coordinateWronskian D c 1 0)
              = w 2 * (w (c 3) * w (coordinateWronskian D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem powIdentity_873 {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem algebraMapInProof_134 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (_algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (heq : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    PrimrecSuccCondition_6 S (subMemSubmodule a (algebraMap K F z) (i, s)) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨hClosedBallMembership, subgroupZMod_3, -⟩, -⟩ := ht
  set c := subMemSubmodule a (algebraMap K F z) (i, s) with hc
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' hs (i, s)).1
  obtain ⟨hc2Impl, hc3, -, -⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hscImpl hR
  have hp0 : 0 < S.finsuppStrictBound (c 0) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr (hscImpl.ne 0)))
  have hnA : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
    unfold firstPairValuationRatio
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hRootNeValuation : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) (pow_ne_zero _ hem)
  have h01Impl : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := by
    by_contra hNeInProof
    have e8 : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio firstPairValuationRatio eighthPowerDifference
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    exact absurd hB.1 (by rw [e8]; exact lt_irrefl _)
  have hX : X = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 := by
    have hp := hpos
    unfold weightedWronskianRatio at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) hNbNonneg), heq, h4,
      powIdentity_873] at hp
    have hZ0 : firstPairValuationRatio S.finsuppStrictBound c ^ 4 * (S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le zero_le two_ne_zero).mp (mul_right_cancel₀ hZ0 hp)).symm
  have hN' : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * X := by
    unfold maxNonnegativeNonnegative at hN
    rwa [ite_eq_left (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨hscImpl, hClosedBallMembership, subgroupZMod_3, hR, h01Impl, hc2Impl, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le hB.2⟩

theorem oneBound_325 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem mulOneOneMulLe_8 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_347 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem addBound_722 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := mulBoundInProof_347 hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (mulOneOneMulLe_8 hap) h)

theorem powBoundInProof_1502 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulOneOneMulLe_8 hap
  | succ n ih =>
    have h := mulBoundInProof_347 hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem symbolEqMul_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem derivationLeibnizInvEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem powEqAdd_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem symbolLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have hKBound_2 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg hKBound_2
  have hE2Impl := addBound_722 hap hh
  have hE1 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_347 hap hg hKBound_2) (powBoundInProof_1502 hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (oneBound_325 w 8) hE2Impl
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [symbolEqMul_5 D δ hg' hk, symbolEqMul_5 D δ hg hh,
      powEqAdd_27 D hg hk, derivationLeibnizInvEq_3 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left hE1 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left hE2Impl _) (mul_le_mul_right (le_max_right _ _) _)

theorem subEqEquivPerm_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c = -(eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have e5 : existsFrameFlat c 1 = c 3 := rfl
  have e6 : existsFrameFlat c 3 = c 1 := rfl
  have e3Impl : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : eighthPowerDifference (existsFrameFlat c) / existsFrameFlat c 3 ^ 8 = eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [e3Impl, e6]
    field_simp
  have e2 : existsFrameFlat c 1 / existsFrameFlat c 3 = (c 1 / c 3)⁻¹ := by
    rw [e5, e6, inv_div]
  have e4 : lam D (existsFrameFlat c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold equivPermLam_2
  rw [e1, e2, e3Impl, e4, e5, e6]
  field_simp
  ring

theorem lamIdentity_75 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam coordinateWronskian
  field_simp

theorem equivPermIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c) := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold eighthPowerDifference
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold coordinateWronskian eighthPowerDifference
  field_simp
  push_cast
  ring

theorem xStrictBound_5 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : maxCoordinateValuation w c = N)
    (hbe : w (eighthPowerDifference c) = w 4 * N ^ 8) (hClosedBallMembership : X ≠ 0) (hX : X = w 2 * maxWronskianRatio D w c ^ 2)
    (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X) (hnn : pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X)
    (symbolInProof_6 : w (equivPermLam_2 D δ c) < X) :
    w (equivPermLam_2 D δ (existsFrameFlat c)) < X := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have ht0Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have inlInr : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hPowEqU : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have hlam : w (lam D c) ^ 2 * w 2 = X := by
    have e : essFiniteTypeEqTrdeg D c = lam D c ^ 2 * (eighthPowerDifference c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold essFiniteTypeEqTrdeg
      ring
    rw [← evalIdentity_27, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, hOneBound_37]
    congr 1
    field_simp
  have hep : w (lam D c) = maxWronskianRatio D w c := by
    have e : w (lam D c) ^ 2 * w 2 = maxWronskianRatio D w c ^ 2 * w 2 := by rw [hlam, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ ht0Impl e)
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := by
    intro h
    apply hClosedBallMembership
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) = w 2 * (w (coordinateWronskian D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, hPowEqU, hc 0, hc 1, hbe, hOneBound_37]
    field_simp
  have hplImpl : w (coordinateWronskian D c 1 0) ≤ max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    have e : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by
      unfold coordinateWronskian
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have hNonnegativeEqUnfold_2 : w (coordinateWronskian D c 1 0) / N ^ 2 ≤ pairedWronskianRatio D w c := by
    unfold pairedWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hplImpl _
  have nonnegativeInProof_10 : pairedWronskianRatio D w c ≤ w 2 * w 2 * maxWronskianRatio D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr hValueNeZero_27)
    calc pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * maxWronskianRatio D w c * maxWronskianRatio D w c := by rw [hX]; simp only [sq, mul_assoc]
  have ht1Impl : w 2 ≤ 1 := le_of_lt h2
  have hleInProof : w (8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (coordinateWronskian D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * maxWronskianRatio D w c) :=
          mul_le_mul_right (le_trans hNonnegativeEqUnfold_2 nonnegativeInProof_10) _
      _ ≤ 1 * (1 * 1 * maxWronskianRatio D w c) :=
          mul_le_mul' ht1Impl (mul_le_mul_left (mul_le_mul' ht1Impl ht1Impl) _)
      _ = maxWronskianRatio D w c := by simp
  have hg : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hMulMemAdjoin := symbolLeMax_2 D hap hg hh
  rw [lamIdentity_75 D c hNeInProof, equivPermIdentity_29 D c hNeInProof hb, max_eq_left hleInProof] at hMulMemAdjoin
  have hEquivPermIdentity_8 : essFiniteTypeEqTrdeg D c = eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold essFiniteTypeEqTrdeg
    ring
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * X := by
    rw [subEqEquivPerm_7 D δ c hNeInProof heq, map_mul, Valuation.map_neg]
    calc w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right hMulMemAdjoin _
      _ = w 2 * w (essFiniteTypeEqTrdeg D c) := by rw [hEquivPermIdentity_8, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [evalIdentity_27]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hClosedBallMembership)
      _ = X := one_mul X
  have e : equivPermLam_2 D δ (existsFrameFlat c) = (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) + equivPermLam_2 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) symbolInProof_6)

theorem charZeroCharZeroOfInjectiveAlgebra_46 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (h1 : firstPairValuationRatio S.finsuppStrictBound c = 1)
    (hs' : SubMatrixRelEqCases D (existsFrameFlat c)) :
    PrimrecSuccCondition_6 S (existsFrameFlat c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, subgroupZMod_3, hR, h01Impl, h2n, valuationIdentity_252, hnb, hXe, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  obtain ⟨-, -, hSingleIdentityDivisibility, -⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hs hR
  obtain ⟨hRLeA, hep⟩ := ltIrreflUnfoldEq D S.finsuppStrictBound S.δ0 c hs hR h1
  have hNeInProof := hs.ne
  have hNoetherian := unfoldLeAntisymmEq_34 S.finsuppStrictBound c
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 2)
  have hmax : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have e := h1
    unfold firstPairValuationRatio at e
    exact (div_eq_one_iff_eq inlInr).mp e
  have hc0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hmax, ← h01Impl, max_self]
  have hc1 : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h01Impl, hc0]
  have e3Impl : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hUnfoldIdentity_25 : eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat c) = eighthPowerGapRatio S.finsuppStrictBound c := by unfold eighthPowerGapRatio; rw [e3Impl, hNoetherian]
  have hPosSemidefIdentity : pairedWronskianRatio D S.finsuppStrictBound (existsFrameFlat c) = pairedWronskianRatio D S.finsuppStrictBound c := by
    show max (S.finsuppStrictBound (coordinateWronskian D c 2 3)) (S.finsuppStrictBound (coordinateWronskian D c 0 1)) / maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 2 = _
    rw [max_comm, hNoetherian]
    rfl
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold eighthPowerGapRatio at e
    exact (div_eq_iff (pow_ne_zero 8 inlInr)).mp e
  have hci : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact valuationIdentity_252
  refine ⟨hs', hX, subgroupZMod_3, hRLeA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3)
    rw [h2n, valuationIdentity_252]
  · show S.finsuppStrictBound (c 0) = _
    rw [hNoetherian, hc0]
  · show S.finsuppStrictBound (c 1) = _
    rw [hNoetherian, hc1]
  · rw [hUnfoldIdentity_25, hnb, hSingleIdentityDivisibility, h1]
  · rw [hXe, hSingleIdentityDivisibility, h1, hep]
  · rw [linearCombinationEquivPermEq D c hNeInProof hs.eq, evalIdentity_27]
  · rw [hPosSemidefIdentity, hep]
    exact hnn
  · refine xStrictBound_5 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity S.small c X (maxCoordinateValuation S.finsuppStrictBound c) hNeInProof hs.eq hs.off.1
      hci rfl hbe hX ?_ evalIdentity_27 hnn symbolInProof_6
    rw [hXe, h1, one_mul]

theorem powBoundInProof_1635 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem oneStrictBound_73 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem symbolLtOne (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (A b : F) (_hA : A ≠ 0) (hb : b ≠ 0) (hDb : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hOrderBound : (4 : F) ≠ 0 := by norm_num
  have hZeroLtIffIdentity_4 : 0 < w 2 := (Valuation.pos_iff w).mpr memComplSingletonIff
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hValuationIdentity_103 : 0 < w 4 := (Valuation.pos_iff w).mpr hOrderBound
  have hE0 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt hValuationIdentity_103)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with hBallIdentity_2
  set P := b ^ 8 with hPdef
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [hBallIdentity_2, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have polynomialInProof_117 : D P = 8 * b ^ 7 * D b := by
    rw [hPdef, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hMulEqPow_8 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, polynomialInProof_117, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [hMulEqPow_8]
    rw [hPdef]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply oneStrictBound_73 w memComplSingletonIff
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 hA2
    · rw [hOneBound_37]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 h2
    · rw [hE, hOneBound_37]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 h2
  · apply oneStrictBound_73 w (mul_ne_zero hOrderBound hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) hValuationIdentity_103
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply oneStrictBound_73 w (mul_ne_zero hOrderBound hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      powBoundInProof_1635 hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) hValuationIdentity_103
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [hPdef, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem symbolLtOne_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (hDb : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have hAlgebraMapNeZero : D b / b ≠ 0 := div_ne_zero hDb hb
  have hlpImpl : 0 < w (D b / b) := (Valuation.pos_iff w).mpr hAlgebraMapNeZero
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ hlpImpl).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le) hOneBound_37))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le) hy) h2

theorem lamLtX_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (d : S.Dir) :
    S.finsuppStrictBound (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) < X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, h01Impl, -, hLtOfLeOfLtIdentity_5, hnb, -, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hOrderBound : (4 : F) ≠ 0 := by norm_num
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hZeroLtIffIdentity_4 : 0 < S.finsuppStrictBound 2 := (Valuation.pos_iff _).mpr memComplSingletonIff
  have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hValuationIdentity_103 : 0 < S.finsuppStrictBound 4 := (Valuation.pos_iff _).mpr hOrderBound
  have hMulLtOneIdentity : S.finsuppStrictBound 4 < 1 := by rw [hOneBound_37]; exact mul_lt_one' hw2Impl hw2Impl
  have hUnderIdentity : 0 < X := zero_lt_iff.mpr hX
  have hValuationIdentity_23 : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := hLtOfLeOfLtIdentity_5.symm
  have hValuationIdentity_50 : 0 < S.finsuppStrictBound (c 1) := (Valuation.pos_iff _).mpr h1
  have hValuationIdentity_79 : 0 < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr h3
  have hDimEqPowLePowRight : S.finsuppStrictBound (c 1) ≤ S.finsuppStrictBound (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with hAEqAdd
  set b := c 1 / c 3 with hBEqMatrix
  have hA0Impl : A ≠ 0 := div_ne_zero h0 h1
  have hb0Impl : b ≠ 0 := div_ne_zero h1 h3
  have hwA : S.finsuppStrictBound A = 1 := by rw [hAEqAdd, map_div₀, h01Impl, div_self (ne_of_gt hValuationIdentity_50)]
  have hwb : S.finsuppStrictBound b ≤ 1 := by
    rw [hBEqMatrix, map_div₀]
    exact (div_le_one₀ hValuationIdentity_79).mpr hDimEqPowLePowRight
  have hCoeffEqPosOfNeZero : c 0 = A * c 1 := by rw [hAEqAdd]; field_simp
  have hOneLeC_3 : c 1 = b * c 3 := by rw [hBEqMatrix]; field_simp
  have lamInProof_78 : lamInProof_60 D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, symbolLam D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have ha1Impl : symbolInProof_2 c = (A ^ 4 - 1) / 2 := rfl
  have hbe : eighthPowerDifference c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold eighthPowerDifference
    rw [hAEqAdd, hBEqMatrix]
    field_simp
  have hPowEqSqLe : equivPermLam_2 D S.δ0 c =
      eighthPowerDifference c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold equivPermLam_2
    rw [hbe]
  clear_value A b
  have hSymbol_8 : coordinateWronskian D c 3 1 = c 3 ^ 2 * D b := by
    unfold coordinateWronskian
    rw [hOneLeC_3, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hEvalDistinct_3 : coordinateWronskian D c 1 0 = c 1 ^ 2 * D A := by
    unfold coordinateWronskian
    rw [hCoeffEqPosOfNeZero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hDb0 : D b ≠ 0 := by
    intro h
    apply hs.atTopAlgebraMap 3 1 (by decide)
    rw [hSymbol_8, h, mul_zero]
  have hSymbol_2 : D A ≠ 0 := by
    intro h
    apply hs.atTopAlgebraMap 1 0 (by decide)
    rw [hEvalDistinct_3, h, mul_zero]
  have hlam : lam D c = D b / b := by
    unfold lam
    rw [hSymbol_8, hOneLeC_3]
    field_simp
  rw [hlam] at lamInProof_78 hat hPowEqSqLe
  have hE : S.finsuppStrictBound (A ^ 8 - 1) = S.finsuppStrictBound 4 := by
    have h := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [h01Impl, max_self, hnA] at h
    have h' : S.finsuppStrictBound (b ^ 8 * (A ^ 8 - 1)) = S.finsuppStrictBound 4 * S.finsuppStrictBound (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, hBEqMatrix, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.finsuppStrictBound 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 hb0Impl)) h'
  have hValuationEqBy_2 : ∀ x : F, S.finsuppStrictBound x ≤ 1 → S.finsuppStrictBound (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have hMatrixNonneg_4 : ∀ x : F, S.finsuppStrictBound 2 < S.finsuppStrictBound x → S.finsuppStrictBound (x + 2) = S.finsuppStrictBound x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.finsuppStrictBound (A - 1) < 1 := by
    by_contra hNeInProof
    have e1 : S.finsuppStrictBound (A - 1) = 1 := le_antisymm (hValuationEqBy_2 A (le_of_eq hwA)) (not_lt.mp hNeInProof)
    have g : ∀ y : F, S.finsuppStrictBound y = 1 → S.finsuppStrictBound (y + 2) = 1 := fun y hy => by
      rw [hMatrixNonneg_4 y (by rw [hy]; exact hw2Impl), hy]
    have e2 : S.finsuppStrictBound (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have e4 : S.finsuppStrictBound (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have e8 : S.finsuppStrictBound (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, e4, g _ e4, one_mul]
    rw [hE] at e8
    exact absurd e8 (ne_of_lt hMulLtOneIdentity)
  have hA2 : S.finsuppStrictBound (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 hw2Impl)
  have frameInProof_4 : S.finsuppStrictBound (A ^ 4 - 1) ≤ S.finsuppStrictBound 2 := by
    by_contra hNeInProof
    have hgt := not_le.mp hNeInProof
    have e : S.finsuppStrictBound (A ^ 8 - 1) = S.finsuppStrictBound (A ^ 4 - 1) * S.finsuppStrictBound (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hMatrixNonneg_4 _ hgt]
    rw [hE, hOneBound_37] at e
    have hlt : S.finsuppStrictBound 2 * S.finsuppStrictBound 2 < S.finsuppStrictBound (A ^ 4 - 1) * S.finsuppStrictBound (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le zero_le
    exact absurd e (ne_of_lt hlt)
  have hSymbolEqBy : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
    rw [ha1Impl, map_div₀]
    exact (div_le_one₀ hZeroLtIffIdentity_4).mpr frameInProof_4
  have hμ : S.finsuppStrictBound (D A / A) ≤ S.finsuppStrictBound 4 * S.finsuppStrictBound (D b / b) := by
    have hn1 : S.finsuppStrictBound (coordinateWronskian D c 0 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ pairedWronskianRatio D S.finsuppStrictBound c := by
      unfold pairedWronskianRatio
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      unfold maxWronskianRatio
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have hprodImpl := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← evalIdentity_27] at hprodImpl
    have hP : S.finsuppStrictBound (coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) ≤ S.finsuppStrictBound (2 * essFiniteTypeEqTrdeg D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact hprodImpl
    have hPowBound_94 : coordinateWronskian D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← hEvalDistinct_3]
      unfold coordinateWronskian
      ring
    have hidImpl : 2 * essFiniteTypeEqTrdeg D c = -(coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [hPowBound_94, hSymbol_8]
      unfold essFiniteTypeEqTrdeg eighthPowerDifference
      rw [hlam, hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
    have hP0 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, hPowBound_94, hSymbol_8]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) hSymbol_2
      have n2Impl : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) hDb0
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero n2Impl (pow_ne_zero _ h3))
    generalize hQ : coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2) = Q at hP hidImpl hP0
    generalize hZImpl : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at hidImpl
    rw [hidImpl, map_mul, Valuation.map_neg] at hP
    have hAevalIdentityIdentity_4 : 1 ≤ S.finsuppStrictBound Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← hZImpl, map_div₀, map_mul, map_mul, map_mul, hwA, one_mul, hE] at hAevalIdentityIdentity_4
    have hμp : 0 < S.finsuppStrictBound (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero hSymbol_2 hA0Impl)
    rw [le_div_iff₀ hμp, one_mul] at hAevalIdentityIdentity_4
    calc S.finsuppStrictBound (D A / A) ≤ S.finsuppStrictBound (D b / b) * S.finsuppStrictBound 4 * S.finsuppStrictBound b := hAevalIdentityIdentity_4
      _ ≤ S.finsuppStrictBound (D b / b) * S.finsuppStrictBound 4 := mul_le_of_le_one_right zero_le hwb
      _ = S.finsuppStrictBound 4 * S.finsuppStrictBound (D b / b) := mul_comm _ _
  have hSubmoduleIdentity_68 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    have e : lamInProof_60 D c * (A ^ 8 - 1) = 4 * essFiniteTypeEqTrdeg D c := by
      rw [lamInProof_78]
      unfold essFiniteTypeEqTrdeg eighthPowerDifference
      rw [hlam, hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
      ring
    have e' := congrArg S.finsuppStrictBound e
    rw [map_mul, map_mul, hE, evalIdentity_27, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt hValuationIdentity_103) e'
  have hm := symbolLtOne arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 hw2Impl hValuationIdentity_23 A b hA0Impl hb0Impl hDb0 hA1 hA2 hE
  have hY : S.finsuppStrictBound ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : equivPermLam_2 D S.δ0 c = lamInProof_60 D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [hPowEqSqLe, lamInProof_78]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold eighthPowerDifference
      rw [hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
      ring
    have h := symbolInProof_6
    rw [e, map_mul, hSubmoduleIdentity_68] at h
    exact (mul_lt_mul_iff_right₀ hUnderIdentity).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← ha1Impl] at hm
  have hZ0 : S.finsuppStrictBound (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) < 1 := by
    have e : A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have hMulNeMulNeZero_7 : S.finsuppStrictBound (symbolLam D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * symbolLam D S.δ0 c =
        (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) - symbolInProof_2 c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hZ0) hSymbolEqBy)
    rw [← e, map_mul, map_pow, hwA, one_pow, one_mul] at h
    exact h
  have hs0 : S.finsuppStrictBound (symbolLam D S.δ0 c + symbolInProof_2 c) < 1 := by
    have e : symbolLam D S.δ0 c + symbolInProof_2 c =
        (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) -
          (A ^ 8 - 1) * symbolLam D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ hZ0 ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hMulNeMulNeZero_7) hMulLtOneIdentity
  have hdir := symbolLtOne_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ hw2Impl hc A b hA0Impl hb0Impl hDb0 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have hsdImpl : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
    have e : symbolLam D (S.δ d) c + symbolInProof_2 c =
        (symbolLam D S.δ0 c + symbolInProof_2 c) +
          (symbolLam D (S.δ d) c - symbolLam D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, hSubmoduleIdentity_68]
  exact mul_lt_of_lt_one_right hUnderIdentity hsdImpl

theorem subLtOne_26 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push Not at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem subLtOne_18 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    subLtOne_26 w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    subLtOne_26 w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact subLtOne_26 w h2 hx h2'

theorem oneIdentity_426 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem mulLtOne_29 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, oneIdentity_426 w hx, one_mul]
  exact hy

theorem subLtOne_9 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := oneIdentity_426 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem powLtOne_24 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact mulLtOne_29 w ih hx

theorem zLtX {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem xStrictBound_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (d : S.Dir) :
    S.finsuppStrictBound (lamSymbolLam D (S.δ d) c) < X := by
  have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, h01Impl, hExpIdentity_9, hLtOfLeOfLtIdentity_5, hnb, hXe, evalIdentity_27, hnn, -⟩ := hC
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := monotoneMapMul S d
  have hE := symbolLeMax_5 D S.finsuppStrictBound (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hSymbol_8 : coordinateWronskian D c 3 1 ≠ 0 := hs.atTopAlgebraMap 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero hSymbol_8 (mul_ne_zero h1 h3)
  have key : lamSymbolLam D (S.δ d) c =
      lamInProof_60 D c * symbolLam D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) / c 2 ^ 6 -
        lamInProof_63 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : scaledDifferentialMinor D (S.δ d) (existsFrameFlat c) 0 = 4 * deletedCoordinateMinor D c (S.δ d ∘ c) 2 := by
      unfold scaledDifferentialMinor
      rw [unfoldMatrixEq_9]
    have hPowIdentity_46 : coordinateWronskian D (existsFrameFlat c) 1 3 = coordinateWronskian D c 3 1 := rfl
    have hLtOfLeOfLtIdentity_3 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := rfl
    have hMulEqZeroIdentity : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    have a0 : existsFrameFlat c 0 = c 2 := rfl
    have a1 : existsFrameFlat c 1 = c 3 := rfl
    have a2 : existsFrameFlat c 2 = c 0 := rfl
    unfold lamSymbolLam equivPerm_6
    rw [hm, hPowIdentity_46, hLtOfLeOfLtIdentity_3, a0, a1, a2]
    simp only [lamInProof_60, symbolLam, lamInProof_63, lam, hMulEqZeroIdentity]
    generalize deletedCoordinateMinor D c (S.δ d ∘ c) 2 = scaledMinorValuationRatio
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = subIsSymm
    generalize coordinateWronskian D c 0 1 = Q
    generalize coordinateWronskian D c 3 1 = P at hSymbol_8 ⊢
    field_simp
    ring
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← hLtOfLeOfLtIdentity_5]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound c := zero_lt_iff.mpr inlInr
  have ha0 : S.finsuppStrictBound (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 1) := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_mul_cancel₀ _ inlInr]
  have hep : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    have hMulEqZeroIdentity : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    rw [hMulEqZeroIdentity, Valuation.map_neg]
    unfold pairedWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact le_max_left _ _
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have hExpEqGcongr : S.finsuppStrictBound 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have hValuationDistinct_35 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rw [div_eq_iff (pow_ne_zero 8 inlInr)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have hLogEqBy_13 : S.finsuppStrictBound (c 1) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 1)
  have he1 : firstPairValuationRatio S.finsuppStrictBound c ≤ 1 := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_le_one₀ hN]
    exact hLogEqBy_13
  have hp0 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have hNonnegativeEqBy_9 : pairedWronskianRatio D S.finsuppStrictBound c ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have h := mul_le_mul' hnn (le_refl (maxWronskianRatio D S.finsuppStrictBound c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) * (maxWronskianRatio D S.finsuppStrictBound c)⁻¹ =
        (S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound c) * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) *
          (maxWronskianRatio D S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have hLamIdentity_59 : essFiniteTypeEqTrdeg D c = lamInProof_60 D c *
      (symbolInProof_2 c ^ 2 + symbolInProof_2 c) := by
    unfold essFiniteTypeEqTrdeg lamInProof_60 symbolInProof_2 eighthPowerDifference
    field_simp
    ring
  have haI : symbolInProof_2 c ^ 2 + symbolInProof_2 c = eighthPowerDifference c / (4 * c 1 ^ 8) := by
    unfold symbolInProof_2 eighthPowerDifference
    field_simp
    ring
  have ha1Impl : S.finsuppStrictBound (symbolInProof_2 c ^ 2 + symbolInProof_2 c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero hValuationDistinct_35 (pow_ne_zero 8 ha0))
  have lamInProof_78 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    rw [← evalIdentity_27, hLamIdentity_59, Valuation.map_mul, ha1Impl, mul_one]
  have hSymbolEqBy_2 : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
    by_contra hc
    push Not at hc
    have e : symbolInProof_2 c ^ 2 + symbolInProof_2 c =
        symbolInProof_2 c * (symbolInProof_2 c + 1) := by ring
    have haddImpl : S.finsuppStrictBound (symbolInProof_2 c + 1) = S.finsuppStrictBound (symbolInProof_2 c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, haddImpl] at ha1Impl
    exact absurd ha1Impl (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have powIdentity_75 : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
    rw [Valuation.map_mul, lamInProof_78] at hH
    by_contra hc
    push Not at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ 1 := by
    have e : symbolLam D (S.δ d) c =
        (symbolLam D (S.δ d) c + symbolInProof_2 c) - symbolInProof_2 c := by ring
    rw [e]
    exact Valuation.map_sub_le _ powIdentity_75.le hSymbolEqBy_2
  have hAv : S.finsuppStrictBound (c 0 / c 1) = 1 := by rw [Valuation.map_div, h01Impl, div_self ha0]
  have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by unfold eighthPowerDifference; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact hExpEqGcongr
  have hA : S.finsuppStrictBound (c 0 / c 1 - 1) < 1 := subLtOne_18 S.finsuppStrictBound ht hAv.le tailInProof_5
  have hOneBound_30 : S.finsuppStrictBound (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, hExpIdentity_9, hLtOfLeOfLtIdentity_5, div_self inlInr]
  have sumFinsuppEquivProdFinsuppInProof_3 : S.finsuppStrictBound ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = eighthPowerDifference c / c 3 ^ 8 := by
      unfold eighthPowerDifference
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, hLtOfLeOfLtIdentity_5, div_lt_one₀ (pow_pos hN 8)]
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 ≤ S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by gcongr
      _ < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) hExpEqGcongr
  have hB : S.finsuppStrictBound (c 2 / c 3 - 1) < 1 := subLtOne_18 S.finsuppStrictBound ht hOneBound_30.le sumFinsuppEquivProdFinsuppInProof_3
  have hR : S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    mulLtOne_29 S.finsuppStrictBound (powLtOne_24 S.finsuppStrictBound hA 2)
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hB) 6)
  have hQ : S.finsuppStrictBound (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (mulLtOne_29 S.finsuppStrictBound
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hA) 6)
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hB) 6))
  have htp : ∀ n : ℕ, S.finsuppStrictBound 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have htposImpl : 0 < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by
    rw [hXe]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hEb : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [h01Impl]
      calc S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 3 1) ≤ S.finsuppStrictBound (c 1) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [hLtOfLeOfLtIdentity_5]
      calc maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ maxCoordinateValuation S.finsuppStrictBound c * (pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
        _ ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr
        _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hubImpl : S.finsuppStrictBound (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, h01Impl]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 3 1) * S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤
          S.finsuppStrictBound 2 * S.finsuppStrictBound (c 1) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have coefficientNormInProof : S.finsuppStrictBound (lamInProof_60 D c * symbolLam D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine zLtX hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, lamInProof_78]
    calc X * S.finsuppStrictBound (symbolLam D (S.δ d) c) ^ 2 *
          S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have hT2Impl : S.finsuppStrictBound (8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h8Impl, hExpIdentity_9,
      div_lt_iff₀ (pow_pos hN 6)]
    refine zLtX (mul_ne_zero hX (pow_ne_zero 6 inlInr)) ?_ (htp 3)
    calc S.finsuppStrictBound 2 ^ 3 * S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.finsuppStrictBound 2 ^ 3 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) ^ 2 := by
          gcongr
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 * S.finsuppStrictBound 2 ^ (3 + 1) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 * S.finsuppStrictBound 2 ^ (3 + 1) := by rw [hK]
  have coefficientNormMvPolynomial : S.finsuppStrictBound (4 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, hExpIdentity_9,
      div_lt_iff₀ (pow_pos hN 6)]
    refine zLtX (mul_ne_zero hX (pow_ne_zero 6 inlInr)) ?_ (htp 2)
    calc S.finsuppStrictBound 2 ^ 2 * S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.finsuppStrictBound (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) ≤
          S.finsuppStrictBound 2 ^ 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) *
          (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) := by
          gcongr
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 * S.finsuppStrictBound 2 ^ (2 + 1) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 * S.finsuppStrictBound 2 ^ (2 + 1) := by rw [hK]
  have hcoordEach_2 : S.finsuppStrictBound (lamInProof_63 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine zLtX hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : lamInProof_63 D c = coordinateWronskian D c 3 1 * coordinateWronskian D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold lamInProof_63 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ htposImpl, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, h01Impl, hLtOfLeOfLtIdentity_5, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.finsuppStrictBound (coordinateWronskian D c 3 1) * S.finsuppStrictBound (coordinateWronskian D c 1 0) * S.finsuppStrictBound (c 1) ^ 7 ≤
          (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * (pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * S.finsuppStrictBound (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * S.finsuppStrictBound (c 1) * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.finsuppStrictBound 2 * X * maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 4) := by gcongr
      _ = X * S.finsuppStrictBound 2 * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ coefficientNormInProof hT2Impl) coefficientNormMvPolynomial) hcoordEach_2

theorem onePointIdentity_52 {F : Type} [Field F] [CharZero F] (charZeroSubmodule hMaxEqBy_8 s submoduleInProof_19 a1 tt e1 onePoint_2 : F)
    (lamInProof_78 : submoduleInProof_19 ≠ 0) (hsub : charZeroSubmodule - hMaxEqBy_8 = 2 * s) (hs : s = submoduleInProof_19 * (a1 ^ 2 + a1))
    (he : e1 = onePoint_2 / 2 - submoduleInProof_19 * tt ^ 2 - hMaxEqBy_8 / 2) :
    charZeroSubmodule = 2 * (onePoint_2 / 2 + submoduleInProof_19 * a1 + 2 * a1 * (submoduleInProof_19 * (tt + a1)) - (submoduleInProof_19 * (tt + a1)) ^ 2 / submoduleInProof_19 - e1) := by
  have h : (submoduleInProof_19 * (tt + a1)) ^ 2 / submoduleInProof_19 = submoduleInProof_19 * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem lamIdentity_131 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    essFiniteTypeEqTrdeg D c = lamInProof_60 D c * (symbolInProof_2 c ^ 2 + symbolInProof_2 c) := by
  unfold essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60 symbolInProof_2
  field_simp
  ring

theorem powEqEquivPerm_5 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    symbolInProof_2 c ^ 2 + symbolInProof_2 c = eighthPowerDifference c / (4 * c 1 ^ 8) := by
  unfold symbolInProof_2 eighthPowerDifference
  field_simp
  ring

theorem mulEqPow_79 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * symbolInProof_2 c = (c 0 / c 1) ^ 4 - 1 := by
  unfold symbolInProof_2
  field_simp


theorem lamLeMul_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hnd : (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2 < maxNonnegative_3 D (S.w d) (S.δ d) c) :
    S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC d
  have hI := xStrictBound_2 arithmeticAllDegreesForm D S c X hC d
  obtain ⟨hs, hX, subgroupZMod_3, -, h01Impl, h2n, -, hnb, -, evalIdentity_27, -, -⟩ := hC
  have hw2Impl : S.w d 2 = S.finsuppStrictBound 2 := algebraMapMapOfNatEq_5 S d
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hRootNeValuation : S.finsuppStrictBound (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hLtOfLeOfNeIdentity_5 : 0 < S.finsuppStrictBound (2 : F) := lt_of_le_of_ne zero_le (Ne.symm hRootNeValuation)
  have hXPos : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.finsuppStrictBound (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = S.finsuppStrictBound (c 1) := by rw [h01Impl, max_self]
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj₀ (pow_ne_zero 8 hnA)] at h
    exact h
  have hValuationDistinct_35 : S.finsuppStrictBound (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have lamInProof_78 : lamInProof_60 D c ≠ 0 := by
    simp [lamInProof_60, lam, hs.ne, hs.atTopAlgebraMap 3 1 (by decide)]
  have hLamIdentity_57 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    have h := evalIdentity_27
    rw [lamIdentity_131 D c (hs.ne 1) (hs.ne 3), map_mul,
      powEqEquivPerm_5 c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero hValuationDistinct_35 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have hidImpl := onePointIdentity_52 (lamInProof_67 D c) (lamInProof_63 D c) (essFiniteTypeEqTrdeg D c) (lamInProof_60 D c)
    (symbolInProof_2 c) (symbolLam D (S.δ d) c) (lamSymbolLam D (S.δ d) c)
    (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) lamInProof_78 (lamEqMul_4 D c hs.ne hs.eq)
    (lamIdentity_131 D c (hs.ne 1) (hs.ne 3)) rfl
  have hPowBound_4 : S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) ≤ S.finsuppStrictBound 2 * X := by
    have hA := (linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR).1
    have hz : maxNonnegativeNonnegative D (S.w d) (S.δ d) c = univSup_4 D (S.w d) (S.δ d) c := by
      unfold maxNonnegativeNonnegative
      rw [ite_eq_right (not_le.mpr hnd)]
    have hle : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 2)
    have hk : equivPermLam 2 c = existsFrameFlat c := rfl
    have e0 : existsFrameFlat c 0 = c 2 := rfl
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (existsFrameFlat c) = S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) := by
      unfold derivativeInProof_2
      rw [unfoldLeAntisymmEq_34, e0, ite_eq_left hA, map_mul, hA]
    rw [← hnuImpl, ← hk]
    exact le_trans hle (hz ▸ hN)
  have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := monotoneInProof_83 (not_lt.mp hcon)
    have hpr : withZeroMap_8 (eighthPowerGapRatio (S.w d) c) = eighthPowerGapRatio S.finsuppStrictBound c := by
      unfold eighthPowerGapRatio
      rw [map_div₀, map_pow, mapZeroValuationEq_3, unfoldApplySupEqSupCompOfLinearEq]
    rw [map_pow, unfoldMapDivEq_2, hpr, hnb] at h1
    have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      unfold firstPairValuationRatio
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.finsuppStrictBound 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' hSmallIdentity_2 hSmallIdentity_2
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := lamLeX D (S.w d) (S.δ d) c X hs (oneStrictBound_51 S d) hR hPowIdentity_156 hZImpl hnd
  have h3 : S.finsuppStrictBound (2 * symbolInProof_2 c * (lamInProof_60 D c *
      (symbolLam D (S.δ d) c + symbolInProof_2 c))) < X := by
    have h1 : S.finsuppStrictBound ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, h01Impl, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, mulEqPow_79]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.finsuppStrictBound ((lamInProof_60 D c *
      (symbolLam D (S.δ d) c + symbolInProof_2 c)) ^ 2 / lamInProof_60 D c) < X := by
    rw [map_div₀, map_pow, hLamIdentity_57, div_lt_iff₀ hXPos, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c) / 2) ≤ X := by
    rw [map_div₀, hw2Impl, div_le_iff₀ hLtOfLeOfNeIdentity_5, mul_comm X]
    exact hPowBound_4
  rw [hidImpl, map_mul, hw2Impl]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (yStrictBound_4 S d _ subgroupZMod_3 h3).le)
    (yStrictBound_4 S d _ subgroupZMod_3 h4).le) (yStrictBound_4 S d _ subgroupZMod_3 hI).le

theorem mulStrictBound_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : primrecSucc X = 0)
    (h : S.finsuppStrictBound g < S.finsuppStrictBound 2 * X) : S.w d g < S.finsuppStrictBound 2 * X := by
  by_contra hc
  have h1 := monotoneInProof_83 (not_lt.mp hc)
  rw [map_mul, mapZeroConvRhsEq hX, mapZeroConvRhsEq (S.hPrimrecSuccEqZero 2),
    mapZeroValuationEq_3] at h1
  exact absurd h (not_lt.mpr h1)

theorem unfoldMapDivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (eighthPowerGapRatio (S.w d) b) = eighthPowerGapRatio S.finsuppStrictBound b := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, mapZeroValuationEq_3, unfoldApplySupEqSupCompOfLinearEq]

theorem mulEqLam_2 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    c 0 * equivPerm_8 D δ c / 2 = c 0 ^ 8 * scaledDifferentialMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  unfold equivPerm_8 lamInProof_63 essFiniteTypeEqTrdeg lam eighthPowerDifference coordinateWronskian
  field_simp
  ring

theorem powEqLam_3 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * scaledDifferentialMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) + essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (lamInProof_60 D c * symbolInProof_2 c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * (symbolLam D δ c + symbolInProof_2 c) *
            (symbolLam D δ c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D δ c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D δ c) *
            symbolLam D δ c) +
      8 * c 0 ^ 8 * (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbolLam D δ c) / c 2 ^ 14 := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  unfold scaledDifferentialMinor essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60 symbolInProof_2 symbolLam
  generalize deletedCoordinateMinor D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring
end lamLtAlgebraMap_2
end submoduleInProof_378
end Arithmetic.FourTermEighthPowers
end
end
