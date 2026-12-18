import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD23

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.EpsDetFinThree -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_372
namespace OfLexInjMaxMulMulLeftTheory

theorem algebraMapBound_53 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X) := by
  intro d s hInsertNotMem epsInProof_15
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_47 := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hValueNonneg_47.1
  have hA := algebraMapLeX_3 hC hT K F D S a z X hz hs hB q hq d s hInsertNotMem epsInProof_15
  have hCardBound_12 := simpAllEq a (algebraMap K F z) q s
  have algebraMapInProof_177 : univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
    rcases hCardBound_12 with h | h
    · rw [h]
    · rw [h, univSupIdentity_7]
  rw [algebraMapInProof_177]
  refine le_trans ?_ (le_max_left _ _)
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hNonnegativeEqBy_4 : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    rw [← residueEqZero_2, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) hbig
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [maxCoordinateValuation, univEqMax_6]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · have hq' := hq
    rw [ToMultisetCondition, ite_eq_left hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : subMemSubmodule a (algebraMap K F z) (q.1, s) = c := by
      rcases hCardBound_12 with h | h
      · exact h
      · exact absurd (h ▸ hInsertNotMem) (notValuationPosIff S c hscImpl hem d)
    rw [hsq] at hInsertNotMem epsInProof_15
    have hPowBound_90 : S.finsuppStrictBound (coordinateWronskian D c 1 3) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hn0Impl)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le hPowBound_90 with h13 | h13
    · obtain ⟨hnb, h23, hPowEqPowLePowLeft_12, hPowEqBy_259⟩ :=
        powBoundInProof_1526 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity c hscImpl hem hpn algebraMapInProof_156 hNonnegativeEqBy_4 h13
      exact nonnegativeLeUnivSup_2 S c hscImpl hem hpn hnb h23 ⟨hPowEqPowLePowLeft_12, hPowEqBy_259⟩ hNonnegativeEqBy_4 d
    · exact nonnegativeLeUnivSup_3 hR K F D S c hscImpl hem hq algebraMapInProof_156 hNonnegativeEqBy_4 h13 d hInsertNotMem epsInProof_15
  · have hq' := hq
    rw [ToMultisetCondition, ite_eq_right hem] at hq'
    obtain ⟨valuationCondition_95, hnb, hnn, -⟩ := hq'
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_406 _ _) (not_lt.mp hem)
    have hRLeA : ToMultisetCondition D S.finsuppStrictBound S.δ0 (existsFrameFlat c) := ifNegLeAntisymm D S.finsuppStrictBound S.δ0 c hscImpl.eq hem hq
    have hq2Impl : subMemSubmodule a (algebraMap K F z) (q.1, !q.2) = existsFrameFlat c := xIdentityEq_3 _ _ q
    have hLeSuccOfLeIdentity : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, !q.2)) := by rw [hq2Impl]; exact hRLeA
    have hz2 := ((hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs (q.1, !q.2)).2 hLeSuccOfLeIdentity).1
    have hz1Impl := (hValueNonneg_47.2 hq).1
    have hzzImpl : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 c := by
      rw [← hq2Impl, ← hz2, hz1Impl]
    have hMaxNonnegativeEqBy_6 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 := by
      rw [hUnfoldIdentity_7, one_mul] at algebraMapInProof_156; exact algebraMapInProof_156
    have hmi := mulBoundInProof_289 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity c hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hnn hMaxNonnegativeEqBy_6
      (by rw [hzzImpl]; exact hMaxNonnegativeEqBy_6)
    have hE : 0 < maxWronskianRatio D S.finsuppStrictBound c := by
      rw [maxWronskianRatio]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.atTopAlgebraMap 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr hn0Impl) 2)
    have h2 : (0 : Γ) < S.finsuppStrictBound 2 := by
      have := charZeroInProof_11 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2 := by
      rw [← hz1Impl]; exact hB.2.2.1
    have hlt := mulLtNonnegative D S.finsuppStrictBound S.δ0 c X hUnfoldIdentity_7 hE h2 hX (residueEqZero_2 ▸ hbig) algebraMapInProof_156
    rw [hUnfoldIdentity_7, one_mul] at hNonnegativeEqBy_4
    exact nonnegativeLeUnivSup S c hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hnn hlt hmi hNonnegativeEqBy_4 d

end OfLexInjMaxMulMulLeftTheory

theorem powEqAlgebraMap_22 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  exact powEqAlgebraMap_14 hC hT K F D S a z X hz hs hB hbig q hq algebraMapInProof_156 residueEqZero_2
    (OfLexInjMaxMulMulLeftTheory.algebraMapBound_53 hR hC hT K F D S a z X hz hs hB hbig q hq algebraMapInProof_156 residueEqZero_2)

def toFunToLex_4 : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def withZeroMap_7 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_4)

theorem monotoneInProof_56 : Monotone withZeroMap_7 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [withZeroMap_7, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem multiplicativeIdentity_43 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap_7 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem xIdentity_146 {x : Γ} (h : primrecSucc x = 0) : withZeroMap_7 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [multiplicativeIdentity_43]
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem withZeroNeZeroIffExistsEq_10 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) :
    withZeroMap_7 x = withZeroMap_7 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [multiplicativeIdentity_43, multiplicativeIdentity_43, h]

theorem valuationNeZeroIffEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : withZeroMap_7 (S.w d g) = withZeroMap_7 (S.finsuppStrictBound g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact withZeroNeZeroIffExistsEq_10 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem monotoneIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound.map ⟨withZeroMap_7, monotoneInProof_56⟩ = S.finsuppStrictBound :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact xIdentity_146 (S.hPrimrecSuccEqZero g)

theorem monotoneIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : (S.w d).map ⟨withZeroMap_7, monotoneInProof_56⟩ = S.finsuppStrictBound :=
  Valuation.ext fun g => by
    exact (valuationNeZeroIffEq_8 S d g).trans (xIdentity_146 (S.hPrimrecSuccEqZero g))

theorem monotoneIdentity_5 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    withZeroMap_7 (v g) = v.map ⟨withZeroMap_7, monotoneInProof_56⟩ g := rfl

theorem monotoneIdentity_6 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (maxCoordinateValuation v x) = maxCoordinateValuation (v.map ⟨withZeroMap_7, monotoneInProof_56⟩) x := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_56 rfl]
  rfl

theorem monotoneIdentity_9 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (firstPairValuationRatio v x) = firstPairValuationRatio (v.map ⟨withZeroMap_7, monotoneInProof_56⟩) x := by
  unfold firstPairValuationRatio
  rw [map_div₀, monotoneInProof_56.map_max, monotoneIdentity_6]
  rfl

theorem monotoneIdentity_7 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (eighthPowerGapRatio v x) = eighthPowerGapRatio (v.map ⟨withZeroMap_7, monotoneInProof_56⟩) x := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, monotoneIdentity_6]
  rfl

theorem monotoneIdentity_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (maxWronskianRatio D v x) = maxWronskianRatio D (v.map ⟨withZeroMap_7, monotoneInProof_56⟩) x := by
  unfold maxWronskianRatio
  rw [map_div₀, map_pow, monotoneIdentity_6,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_56 rfl]
  rfl

theorem nonnegativeIdentity_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (pairedWronskianRatio D v x) = pairedWronskianRatio D (v.map ⟨withZeroMap_7, monotoneInProof_56⟩) x := by
  unfold pairedWronskianRatio
  rw [map_div₀, map_pow, monotoneInProof_56.map_max, monotoneIdentity_6]
  rfl

theorem maxNonnegativeIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (hvImpl : v.map ⟨withZeroMap_7, monotoneInProof_56⟩ = v) :
    withZeroMap_7 (maxNonnegative_3 D v δ x) = maxNonnegative_3 D v δ x := by
  unfold maxNonnegative_3 weightedWronskianRatio
  rw [monotoneInProof_56.map_max, monotoneInProof_56.map_max, apply_ite withZeroMap_7, map_zero]
  simp only [map_pow, map_mul, map_div₀, monotoneInProof_56.map_max, nonnegativeIdentity_18,
    monotoneIdentity_7, monotoneIdentity_20, monotoneIdentity_9, monotoneIdentity_5, hvImpl]

theorem xIdentity_205 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem finCasesEq_20 {F : Type} (x : Fin 4 → F) : existsFrameFlat x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem univBound_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D (existsFrameFlat y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [finCasesEq_20]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem unfoldLeAntisymmEq_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : maxWronskianRatio D v (existsFrameFlat x) = maxWronskianRatio D v x := by
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold maxWronskianRatio
  rw [hA]
  congr 1
  apply le_antisymm (univBound_25 D v x)
  have h := univBound_25 D v (existsFrameFlat x)
  rwa [xIdentity_205] at h

theorem univSupIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    univSup_4 D v δ (existsFrameFlat x) = univSup_4 D v δ x := by
  have h0 : equivPermLam 0 (existsFrameFlat x) = equivPermLam 2 x := rfl
  have h1 : equivPermLam 1 (existsFrameFlat x) = equivPermLam 3 x := by funext i; fin_cases i <;> rfl
  have h2 : equivPermLam 2 (existsFrameFlat x) = equivPermLam 0 x := xIdentity_205 x
  have h3 : equivPermLam 3 (existsFrameFlat x) = equivPermLam 1 x := by funext i; fin_cases i <;> rfl
  unfold univSup_4
  simp only [univEqMax_6, h0, h1, h2, h3]
  exact max_comm _ _

theorem valuePos_273 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) : 0 < maxCoordinateValuation v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem oneBound_259 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) : firstPairValuationRatio v x ≤ 1 := by
  unfold firstPairValuationRatio
  rw [div_le_one₀ (valuePos_273 v x hNeInProof)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem valuePosUnfold {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) (h1 : firstPairValuationRatio v x < 1) (h2 : firstPairValuationRatio v (existsFrameFlat x) < 1) : False := by
  have hpos := valuePos_273 v x hNeInProof
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold firstPairValuationRatio at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : maxCoordinateValuation v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := univEqMax_6
  have h2' : max (v (x 2)) (v (x 3)) < maxCoordinateValuation v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem xIdentityEq_2 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : subMemSubmodule a ζ (q.1, s) = subMemSubmodule a ζ q ∨ subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [subMemSubmodule, resultantIffRoots, xIdentity_205]

theorem algebraMapEqUnivSup (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by
    by_contra h
    have h' := monotoneInProof_56 (not_lt.mp h)
    rw [map_one, valuationNeZeroIffEq_8, xIdentity_146 (S.hPrimrecSuccEqZero 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hEps_27, -, -⟩ := hC0Impl hq
  obtain ⟨hx0, argumentInProof⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, hfam⟩ := argumentInProof d
  obtain ⟨s', hs'⟩ := hfam q.1 ⟨q.2, hq⟩
  obtain ⟨-, carrierInProof_16⟩ := hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ hs (q.1, s')
  obtain ⟨hHsInProof_6, hHsInProof_15, -⟩ := carrierInProof_16 hs'
  have hCardBound_12 := xIdentityEq_2 a (algebraMap K F z) q s'
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  set c' := subMemSubmodule a (algebraMap K F z) (q.1, s') with hc'
  have hem : firstPairValuationRatio S.finsuppStrictBound c' = firstPairValuationRatio S.finsuppStrictBound c ∧ maxWronskianRatio D S.finsuppStrictBound c' = maxWronskianRatio D S.finsuppStrictBound c := by
    rcases hCardBound_12 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, unfoldLeAntisymmEq_29]⟩
      have hA : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1 := by
        intro hlt
        have hdltImpl : firstPairValuationRatio (S.w d) c < 1 := by
          by_contra hgeImpl
          have h' := monotoneInProof_56 (not_lt.mp hgeImpl)
          rw [map_one, monotoneIdentity_9, monotoneIdentity_12] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := valuePosUnfold (S.w d) c hscImpl.ne hdltImpl
        rw [h] at hs'
        unfold ToMultisetCondition at hs'
        rw [ite_eq_right hna, xIdentity_205] at hs'
        exact absurd hs'.1 (ne_of_lt hdltImpl)
      have hq' := hq
      unfold ToMultisetCondition at hq'
      rw [ite_eq_right hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hA)).symm
  have hnd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) c' * maxWronskianRatio D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := monotoneInProof_56 hle
    rw [← hHsInProof_6, withZeroNeZeroIffExistsEq_10 hxd hx0 hlg, hEps_27,
      maxNonnegativeIdentity_14 D S.finsuppStrictBound S.δ0 c (monotoneIdentity_11 S)] at hm
    simp only [map_pow, map_mul, monotoneIdentity_9, monotoneIdentity_20, monotoneIdentity_5,
      monotoneIdentity_12, hem.1, hem.2] at hm
    exact algebraMapInProof_156 hm
  rw [hHsInProof_15, maxNonnegativeNonnegative, ite_eq_right hnd]
  rcases hCardBound_12 with h | h
  · rw [h]
  · rw [h, univSupIdentity_13]

theorem powEqAlgebraMap_12 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (valuationAlgebraMap_5 : ∀ mvPolynomialInProof : Fin 4, univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) → ∀ d,
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) -
        equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq, oneIdentityMaxIdentityEq S.finsuppStrictBound a (oneIdentity_198 S.finsuppStrictBound hζ)]
    exact mul_comm _ _
  · refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.finsuppStrictBound 2 * X)) _ 1 fun d => ?_
    refine ⟨equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)), ?_, valuationAlgebraMap_5 mvPolynomialInProof hk0Impl d⟩
    have h1 := derivativeEqEquivPerm D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))
    rw [finCasesMaxCommEq, oneIdentityMaxIdentityEq (S.w d) a (oneIdentity_198 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, algebraMapEqUnivSup hC hT K F D S a z hz hs q hq algebraMapInProof_156 d]
    exact le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d)
      (equivPermLam k (subMemSubmodule a (algebraMap K F z) q))) (Finset.mem_univ mvPolynomialInProof)) (le_max_left _ _)

theorem equivPermStrictBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (hbrImpl : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) S.δ0 b) < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b))
    (hdl : S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b)) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b) < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
  have h := Valuation.map_add S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) S.δ0 b)
    (equivPerm_51 D (S.w d) S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt hbrImpl hdl)

def equivPerm_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  coordinateWronskian D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14

namespace OfLexInjMaxMulMulLeftTheory_2

theorem equivPermIdentity_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    equivPerm_6 D δ b - equivPerm_8 D δ b = equivPerm_46 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have hSNeDivNeZero : (0 : Fin 4).succAbove 0 = 1 := rfl
  have subringInProof_89 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hSuccAboveIdentity : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hSuccAboveIdentity_2 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hSuccAboveIdentity_5 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hSuccAboveIdentity_3 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : equivPerm_6 D δ b - equivPerm_8 D δ b - equivPerm_46 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [equivPerm_6, equivPerm_8, equivPerm_46, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, eighthPowerDifference, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, hSNeDivNeZero, subringInProof_89, hSuccAboveIdentity, hSuccAboveIdentity_2, hSuccAboveIdentity_5, hSuccAboveIdentity_3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem powIdentity_644 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (finsuppStrictBound w1Impl w2Impl submoduleExpSym : F)
    (heq : finsuppStrictBound ^ 2 + submoduleExpSym ^ 2 = w1Impl ^ 2 + w2Impl ^ 2) :
    (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 = (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym ∧
      ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ^ 2 - (finsuppStrictBound ^ 2 - w1Impl ^ 2) * (finsuppStrictBound ^ 2 - w2Impl ^ 2) =
        2 * ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 * submoduleExpSym ^ 2 + (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) *
          ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym + finsuppStrictBound * ((finsuppStrictBound - w1Impl) + (finsuppStrictBound - w2Impl)))) -
          4 * (finsuppStrictBound ^ 2 * ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) := by
  have hsq : (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 =
      2 * ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym) := by
    linear_combination (-1 : F) * heq
  have h1 : (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 = (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(submoduleExpSym ^ 2)) * heq

theorem powLeMax_67 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (finsuppStrictBound w1Impl w2Impl submoduleExpSym : F) (Q : Γ) (h3 : v submoduleExpSym = Q)
    (heq : finsuppStrictBound ^ 2 + submoduleExpSym ^ 2 = w1Impl ^ 2 + w2Impl ^ 2) :
    v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ max (v ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) (v 2 * Q ^ 2) := by
  have hidImpl := (powIdentity_644 h2 finsuppStrictBound w1Impl w2Impl submoduleExpSym heq).1
  have hy2 : v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) * v 2 = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2)) (v ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q := by
      have h := v.map_add ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl)) ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym)
      rw [← hidImpl, map_mul (v) (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) submoduleExpSym, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have logHeightLeFinrank : v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ≤ v 2 * Q := by
      rcases eq_or_ne (v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl)) 0 with hMulNeMulNeZero_4 | hMulNeMulNeZero_4
      · rw [hMulNeMulNeZero_4]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr hMulNeMulNeZero_4)
        calc v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 :=
              (sq _).symm
          _ = v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * (v 2 * Q) := by ac_rfl
    calc v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' logHeightLeFinrank le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem mBound_48 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem powBoundInProof_1646 {F : Type} [Field F] (v : Valuation F Γ) (g y e finsuppStrictBound submoduleExpSym P R : F)
    (N M : Γ) (ht1Impl : v 2 ≤ 1) (epsInProof_14 : v (P * R) ≤ M) (htMImpl : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v finsuppStrictBound = N ^ 4)
    (hPowIdentity_11 : v submoduleExpSym = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * submoduleExpSym ^ 2 + P * R * (e * submoduleExpSym + finsuppStrictBound * (P + R))) -
      4 * (finsuppStrictBound ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have hNDistinct : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have hinImpl : v (e * submoduleExpSym + finsuppStrictBound * (P + R)) ≤ N ^ 8 := by
    rw [← hNDistinct, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, hPowIdentity_11]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * submoduleExpSym ^ 2 + P * R * (e * submoduleExpSym + finsuppStrictBound * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, hPowIdentity_11, hNDistinct]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' epsInProof_14 hinImpl
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl ht1Impl
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans htMImpl)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' ht1Impl le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (finsuppStrictBound ^ 2), map_pow, hw0, hNDistinct]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl epsInProof_14)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem powLeMax_41 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 subringInProof_36 : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (hc2Impl : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v subringInProof_36 / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v subringInProof_36 / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, hc2Impl]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have h8Impl : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc2Impl]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), h8Impl]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v subringInProof_36 / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have hNDistinct : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ hNDistinct
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem equivPermLeMax_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hallImpl : ∀ i, v (b i) = maxCoordinateValuation v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * maxCoordinateValuation v b ^ 8)
    (hjm : maxScaledMinorRatio D v δ b ≤ maxWronskianRatio D v b) :
    maxCoordinateValuation v b * v (equivPerm_46 D δ b) ≤
      v 2 * maxWronskianRatio D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) := by
  have inlInr : 0 < maxCoordinateValuation v b := by
    rw [← hallImpl 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have ht1Impl : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = maxCoordinateValuation v b ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hPowIdentity_191 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have hNDistinct : (maxCoordinateValuation v b ^ 4) ^ 2 = maxCoordinateValuation v b ^ 8 := by rw [← pow_mul]
  have hy := powLeMax_67 v h2 _ _ _ _ _ (hw 3) hPowIdentity_191
  rw [hNDistinct] at hy
  have hidImpl := (powIdentity_644 h2 _ _ _ _ hPowIdentity_191).2
  have hMatrixMembership : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ maxCoordinateValuation v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ maxCoordinateValuation v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have hplImpl : v (coordinateWronskian D b 1 3) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (scaledDifferentialMinor D δ b 2) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 3 := by
    have h := (Finset.le_sup (f := scaledMinorValuationRatio D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold scaledMinorValuationRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 3)] at h
  have hbe : eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold eighthPowerDifference; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := mBound_48 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * maxCoordinateValuation v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) * maxCoordinateValuation v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos inlInr 8)]
    exact le_max_left _ _
  rw [equivPerm_46, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), hidImpl]
  exact powLeMax_41 v _ _ _ _ _ _ _ _ _ _ inlInr (hallImpl 0) (hallImpl 2) hplImpl hmi hM
    (powBoundInProof_1646 v _ _ _ _ _ _ _ _ _ ht1Impl (le_max_left _ _) (le_max_right _ _) hrel hy hMatrixMembership
      (hw 0) (hw 3) hs) hH

theorem maxBound_62 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have isUnitInProof_124 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v isUnitInProof_124
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have hPowEqAlgebraMap : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left hPowEqAlgebraMap, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem maxBound_156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hallImpl : ∀ i, v (c i) = maxCoordinateValuation v c) :
    (maxWronskianRatio D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / maxCoordinateValuation v c ^ 4) (v 2)) ^ 2 ≤
             max (weightedWronskianRatio D v c) ((v 2 * maxWronskianRatio D v c ^ 2) ^ 2) ∧
      (maxWronskianRatio D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / maxCoordinateValuation v c ^ 4) (v 2)) ^ 2 ≤
        max (weightedWronskianRatio D v c) ((v 2 * maxWronskianRatio D v c ^ 2) ^ 2) := by
  have hN : maxCoordinateValuation v c ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : firstPairValuationRatio v c = 1 := by
    unfold firstPairValuationRatio
    rw [hallImpl 0, hallImpl 1, max_self, div_self hN]
  have hpos : weightedWronskianRatio D v c = (maxWronskianRatio D v c ^ 2) ^ 2 * (v (eighthPowerDifference c) / (maxCoordinateValuation v c ^ 4) ^ 2) ^ 2 /
      max (v (eighthPowerDifference c) / (maxCoordinateValuation v c ^ 4) ^ 2) (v 4) := by
    unfold weightedWronskianRatio eighthPowerGapRatio
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = maxCoordinateValuation v c ^ 4 := fun i => by rw [map_pow, hallImpl]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = eighthPowerDifference c := by
    unfold eighthPowerDifference
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = eighthPowerDifference c := by
    unfold eighthPowerDifference
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := maxBound_62 v (c 0 ^ 4) (c 1 ^ 4) (maxCoordinateValuation v c ^ 4) (maxWronskianRatio D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := maxBound_62 v (c 2 ^ 4) (c 3 ^ 4) (maxCoordinateValuation v c ^ 4) (maxWronskianRatio D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem univIdentity_106 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem succAboveSuccAboveNeEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (deletedCoordinateMinor D (a ∘ σ) (c ∘ σ) k) = v (deletedCoordinateMinor D a c (σ k)) := by
  have hNeInProof : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (hNeInProof i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let equivPerm_60 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix equivPerm_60 id := by
    ext i j
    simp [equivPerm_60, hτ]
  unfold deletedCoordinateMinor
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign equivPerm_60) with h | h <;> simp [h]

theorem univIdentityUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxCoordinateValuation v (b ∘ σ) = maxCoordinateValuation v b ∧ maxWronskianRatio D v (b ∘ σ) = maxWronskianRatio D v b ∧ maxScaledMinorRatio D v δ (b ∘ σ) = maxScaledMinorRatio D v δ b := by
  have hA : maxCoordinateValuation v (b ∘ σ) = maxCoordinateValuation v b := univIdentity_106 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hA]
    congr 1
    exact univIdentity_106 (fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, scaledMinorValuationRatio D v δ (b ∘ σ) k = scaledMinorValuationRatio D v δ b (σ k) := by
      intro k
      simp only [scaledMinorValuationRatio, hA]
      congr 1
      show v (4 * deletedCoordinateMinor D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * deletedCoordinateMinor D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, succAboveSuccAboveNeEq]
    unfold maxScaledMinorRatio
    rw [show scaledMinorValuationRatio D v δ (b ∘ σ) = fun k => scaledMinorValuationRatio D v δ b (σ k) from funext h]
    exact univIdentity_106 _ σ

theorem keyMaxEq {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra hNeInProof
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) hNeInProof
    have minpolyInProof_4 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have h8Impl : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, minpolyInProof_4] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem valuePosUnfoldEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : firstPairValuationRatio v c = 1)
    (h2 : firstPairValuationRatio v (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio v c < 1) : ∀ i, v (c i) = maxCoordinateValuation v c := by
  have hpos := valuePos_273 v c hc
  have hA : maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := finCasesMaxCommEq v c 2
  unfold firstPairValuationRatio at h1 h2
  unfold eighthPowerGapRatio eighthPowerDifference at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = maxCoordinateValuation v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := keyMaxEq v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, e3Impl⟩ := keyMaxEq v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem existsEquivPerm_11 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), equivPermLam k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem powIdentity_668 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    equivPermLam k c 0 ^ 8 + equivPermLam k c 3 ^ 8 = equivPermLam k c 1 ^ 8 + equivPermLam k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem powIdentity_782 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (equivPermLam k c 0 ^ 4 - equivPermLam k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (equivPermLam k c 0 ^ 4 - equivPermLam k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem epsLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (hallImpl : ∀ i, v (c i) = maxCoordinateValuation v c) (hjm : maxScaledMinorRatio D v δ c < maxWronskianRatio D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = maxCoordinateValuation v (c ∘ σ)) ∧
      maxScaledMinorRatio D v δ (c ∘ σ) ≤ maxWronskianRatio D v (c ∘ σ) ∧ maxCoordinateValuation v (c ∘ σ) = maxCoordinateValuation v c ∧ maxWronskianRatio D v (c ∘ σ) = maxWronskianRatio D v c := by
  obtain ⟨h1, h2, h3⟩ := univIdentityUnfoldEq D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact hallImpl (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem equivPermIdentity_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : equivPerm_6 D δ ![b 0, b 2, b 1, b 3] = equivPerm_6 D δ b := by
  simp [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem maxLeY {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (hb0Impl : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (hcomapImpl : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (submoduleMatrix_8 : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, hb0Impl, hb2, max_self])
  have hValuationIdentity : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact hcomapImpl
    · rw [h]; exact submoduleMatrix_8
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left hValuationIdentity) (le_max_right _ _)) _) hle

theorem equivPermStrictBound_6 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (hPrimrecSuccEqZero_2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hallImpl : ∀ i, v (b i) = maxCoordinateValuation v b)
    (hjm : maxScaledMinorRatio D v δ b ≤ maxWronskianRatio D v b) (Y : Γ)
    (hY : maxWronskianRatio D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) ≤ Y)
    (hbig : v 2 * Y < maxCoordinateValuation v b * v (equivPerm_6 D δ b)) :
    v (equivPerm_6 D δ b - equivPerm_8 D δ b) < v (equivPerm_6 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ hPrimrecSuccEqZero_2 hap).1 b heq
  have hA := equivPermIdentity_42 D δ b hb heq hD
  have hB := equivPermLeMax_10 D v δ b h2 hb heq hallImpl hrel hjm
  rw [hA]
  by_contra hgeImpl
  have h1 : maxCoordinateValuation v b * v (equivPerm_6 D δ b) ≤ maxCoordinateValuation v b * v (equivPerm_46 D δ b) :=
    mul_le_mul_right (not_lt.mp hgeImpl) _
  have h3 : v 2 * maxWronskianRatio D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le hbig (h1.trans (hB.trans h3)))

theorem equivPermStrictBound_9 (hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hxi, -, -⟩ := hC0Impl hq
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hem)
  have hq' := hq
  unfold ToMultisetCondition at hq'
  rw [ite_eq_right hem] at hq'
  obtain ⟨valuationCondition_95, hnb, -, hjm⟩ := hq'
  have hallImpl := valuePosUnfoldEq S.finsuppStrictBound c hscImpl.ne hscImpl.eq hUnfoldIdentity_7 valuationCondition_95 hnb
  have hN := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have hMaxIdentity_8 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have hExpIdentity_7 : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 :=
    le_trans (by unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)) hMaxIdentity_8
  have hdpImpl : (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp algebraMapInProof_156
    rw [hUnfoldIdentity_7, one_mul] at h
    exact h.le.trans hMaxIdentity_8
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := maxBound_156 D S.finsuppStrictBound c hscImpl.ne hscImpl.eq hallImpl
  have hAbsNonnegIdentity := hcomapImpl.trans (max_le hExpIdentity_7 hdpImpl)
  have realInProof_136 := submoduleMatrix_8.trans (max_le hExpIdentity_7 hdpImpl)
  have hPowIdentity_350 := powIdentity_668 c hscImpl.eq mvPolynomialInProof
  have hPb := powIdentity_782 S.finsuppStrictBound c mvPolynomialInProof
  obtain ⟨σ, hσ⟩ := existsEquivPerm_11 c mvPolynomialInProof
  generalize hBEqMatrix : equivPermLam mvPolynomialInProof c = b at hk0Impl hPowIdentity_350 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, hHballEpsLe, isIntegralAdjoin_72, hEqInProof_66⟩ := epsLe D S.finsuppStrictBound S.δ0 c σ hscImpl.ne hallImpl hjm
  have hY0Impl := maxLeY S.finsuppStrictBound (c ∘ σ) c (maxCoordinateValuation S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) X hN
    ((hball 0).trans isIntegralAdjoin_72) ((hball 2).trans isIntegralAdjoin_72) hPb hAbsNonnegIdentity realInProof_136
  have hY := hY0Impl
  rw [← isIntegralAdjoin_72, ← hEqInProof_66] at hY
  have hF0 : equivPerm_51 D S.finsuppStrictBound S.δ0 (c ∘ σ) = equivPerm_6 D S.δ0 (c ∘ σ) := by
    unfold equivPerm_51; rw [ite_eq_left (hball 0)]
  have hCardEqBy_7 : S.finsuppStrictBound 2 * X < maxCoordinateValuation S.finsuppStrictBound (c ∘ σ) * S.finsuppStrictBound (equivPerm_6 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← derivativeEqEquivPerm, ← hk0Impl, ← residueEqZero_2]; exact hbig
  have hkeyImpl := equivPermStrictBound_6 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity (c ∘ σ) hb hPowIdentity_350 hball hHballEpsLe X
    hY hCardEqBy_7
  rw [hF0]
  unfold equivPerm_51
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at hCardEqBy_7; exact not_lt_zero hCardEqBy_7
  · exact hkeyImpl
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, hEps_22, hEps_23, hEps_24, hEps_28⟩ :=
      epsLe D S.finsuppStrictBound S.δ0 c ((Equiv.swap 1 2).trans σ) hscImpl.ne hallImpl hjm
    rw [← equivPermIdentity_25 D S.δ0 (c ∘ σ), hb']
    refine equivPermStrictBound_6 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity _ hb2 ?_ hEps_22 hEps_23 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [hPowIdentity_350, add_comm]
    · rw [hEps_28, hEps_24, ← hb']
      change maxWronskianRatio D S.finsuppStrictBound c ^ 2 * max (S.finsuppStrictBound (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / maxCoordinateValuation S.finsuppStrictBound c ^ 8) (S.finsuppStrictBound 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact hY0Impl
    · rw [hEps_24, ← isIntegralAdjoin_72, ← hb', equivPermIdentity_25]
      exact hCardEqBy_7

theorem linearCombinationMaxEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have hvImpl := Valuation.map_sub_eq_of_lt_right v h8Impl
    rw [hd, map_pow] at hvImpl
    rw [max_eq_right (le_of_lt hlt), ← hvImpl] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have hvImpl := Valuation.map_sub_eq_of_lt_left v h8Impl
    rw [hd, map_pow] at hvImpl
    rw [max_eq_left (le_of_lt hgt), ← hvImpl] at hs
    exact absurd hs (lt_irrefl _)

theorem maxMaxEqRightLt {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
  have h23 := linearCombinationMaxEq v c heq h
  have h4 : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem equivPermIdentity_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hvImpl : v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c)
    (hv' : v' (c 0) < maxCoordinateValuation v' c ∧ v' (c 1) < maxCoordinateValuation v' c ∧ v' (c 2) = maxCoordinateValuation v' c ∧ v' (c 3) = maxCoordinateValuation v' c)
    (k : Fin 4) : equivPerm_51 D v' δ (equivPermLam k c) = equivPerm_51 D v δ (equivPermLam k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := hvImpl
  obtain ⟨h0Impl, h1Impl, h2', h3Impl⟩ := hv'
  unfold equivPerm_51
  rw [finCasesMaxCommEq, finCasesMaxCommEq]
  fin_cases k <;>
    simp [equivPermLam, existsFrameFlat, h2, h3, h2', h3Impl, ne_of_lt h0, ne_of_lt h1, ne_of_lt h0Impl, ne_of_lt h1Impl]

theorem equivPermStrictBound_4 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (_hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (_algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, -⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hpos := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : maxCoordinateValuation S.finsuppStrictBound c = max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) :=
    univEqMax_6
  have hm0 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := maxMaxEqRightLt S.finsuppStrictBound c hscImpl.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have hmdImpl : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact eqOrNeZeroLtIffLt S (by rw [h2]; exact h0) d
    · exact eqOrNeZeroLtIffLt S (by rw [h2]; exact h1) d
  rw [equivPermIdentity_22 D S.finsuppStrictBound (S.w d) S.δ0 c hs0 (maxMaxEqRightLt (S.w d) c hscImpl.eq hmdImpl) mvPolynomialInProof,
    sub_self, map_zero]
  have hn := derivativeEqEquivPerm D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)
  rw [← hk0Impl, ← residueEqZero_2] at hn
  have hp : 0 < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le hbig
  rw [hn] at hp
  refine zero_lt_iff.mpr fun h0Impl => ?_
  rw [h0Impl, mul_zero] at hp
  exact lt_irrefl _ hp

theorem nIdentity_57 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra hNeInProof
  have hlt : v g < N := lt_of_le_of_ne hg hNeInProof
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have h8Impl : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt h8Impl hd))

theorem nIdentityMaxCommEq {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨nIdentity_57 v N g h hmax hd,
    nIdentity_57 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem unfoldDivEqOneIffEqEq {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : maxCoordinateValuation v x ≠ 0) (h1 : firstPairValuationRatio v x = 1)
    (h2 : firstPairValuationRatio v (existsFrameFlat x) = 1) (hnb : eighthPowerGapRatio v x < 1) : ∀ i, v (x i) = maxCoordinateValuation v x := by
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold firstPairValuationRatio at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = maxCoordinateValuation v x := h2
  unfold eighthPowerGapRatio at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have hd2Impl : v (x 2 ^ 8 - x 3 ^ 8) < maxCoordinateValuation v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = eighthPowerDifference x := by unfold eighthPowerDifference; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := nIdentityMaxCommEq v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := nIdentityMaxCommEq v _ _ _ h2' hd2Impl
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem existsEquivPerm_8 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), equivPermLam k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem powBoundInProof_1862 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : maxCoordinateValuation v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : maxScaledMinorRatio D v δ x ≤ maxWronskianRatio D v x) (k : Fin 4) :
    v (scaledDifferentialMinor D δ x k ^ 2 - scaledDifferentialMinor D δ' x k ^ 2) ≤ v 8 * maxWronskianRatio D v x ^ 2 * maxCoordinateValuation v x ^ 6 := by
  have hB := subLePow_5 D v δ δ' φ x hφ k
  have h8Impl : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (scaledDifferentialMinor D δ x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 := by
    have h1 : scaledMinorValuationRatio D v δ x k ≤ maxScaledMinorRatio D v δ x := Finset.le_sup (f := scaledMinorValuationRatio D v δ x) (Finset.mem_univ k)
    have h3 : v (scaledDifferentialMinor D δ x k) = scaledMinorValuationRatio D v δ x k * maxCoordinateValuation v x ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' h8Impl)
  have hs : v (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 := by
    have e : scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k = 2 * scaledDifferentialMinor D δ x k + (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : scaledDifferentialMinor D δ x k ^ 2 - scaledDifferentialMinor D δ' x k ^ 2 =
      (scaledDifferentialMinor D δ x k - scaledDifferentialMinor D δ' x k) * (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) * v (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k)
        ≤ (v 8 * (maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3)) * (maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * maxWronskianRatio D v x ^ 2 * maxCoordinateValuation v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mulLtE_3 (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem equivPermEqPow_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (equivPerm_6 D δ x - equivPerm_6 D δ' x) = v (scaledDifferentialMinor D δ x 0 ^ 2 - scaledDifferentialMinor D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : equivPerm_6 D δ x - equivPerm_6 D δ' x = (scaledDifferentialMinor D δ x 0 ^ 2 - scaledDifferentialMinor D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold equivPerm_6; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem equivPermEqPow_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (equivPerm_8 D δ x - equivPerm_8 D δ' x) =
      v (scaledDifferentialMinor D δ x 2 ^ 2 - scaledDifferentialMinor D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : equivPerm_8 D δ x - equivPerm_8 D δ' x =
      (scaledDifferentialMinor D δ x 2 ^ 2 - scaledDifferentialMinor D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold equivPerm_8; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem equivPermStrictBound (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hxi, -, -⟩ := hC0Impl hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  set b := equivPermLam mvPolynomialInProof c with hb
  have h2 : S.finsuppStrictBound 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (valuePos_273 S.finsuppStrictBound c hscImpl.ne)
  have hR := hq
  unfold ToMultisetCondition at hR
  rw [ite_eq_right hem] at hR
  obtain ⟨valuationCondition_95, hnb, -, hjm⟩ := hR
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hem)
  have hallImpl := unfoldDivEqOneIffEqEq S.finsuppStrictBound c hscImpl.eq hN hUnfoldIdentity_7 valuationCondition_95 hnb
  have hE : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
    have hAlgebraMapEqEquivPerm : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
      rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq]
    have hX : S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [hUnfoldIdentity_7, one_mul] at algebraMapInProof_156
      refine lt_of_lt_of_le (not_le.mp algebraMapInProof_156) ?_
      rw [← hxi]; exact hB.2.2.1
    have h8Impl : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [h8Impl, ← hAlgebraMapEqEquivPerm]
    refine lt_of_le_of_lt ?_ hbig
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := existsEquivPerm_8 c mvPolynomialInProof
  rw [← hb] at hσ
  obtain ⟨isIntegralAdjoin_72, hEqInProof_66, hHballEpsLe⟩ := univIdentityUnfoldEq D S.finsuppStrictBound S.δ0 c σ
  rw [← hσ] at isIntegralAdjoin_72 hEqInProof_66 hHballEpsLe
  have hball : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i; rw [hσ]; exact hallImpl (σ i)
  have hDetFinThree_6 : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by rw [isIntegralAdjoin_72]; exact hN
  have hEps_20 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 b ≤ maxWronskianRatio D S.finsuppStrictBound b := by rw [hHballEpsLe, hEqInProof_66]; exact hjm.le
  have hPowIdentity_762 : maxCoordinateValuation S.finsuppStrictBound c ^ 7 / maxCoordinateValuation S.finsuppStrictBound c ^ 14 * maxCoordinateValuation S.finsuppStrictBound c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) = G at hE ⊢
  unfold equivPerm_51
  split_ifs with hi1 hi2Impl
  · rw [equivPermEqPow_18, hball 0]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hDetFinThree_6 h2 hEps_20 0
    rw [hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [equivPermEqPow_6, hball 0, hball 2]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hDetFinThree_6 h2 hEps_20 2
    rw [hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ hPowIdentity_762 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hxNImpl, hEquivSwap_3, hEquivSwap_2⟩ := univIdentityUnfoldEq D S.finsuppStrictBound S.δ0 b (Equiv.swap 1 2)
    rw [hb', equivPermEqPow_6]
    have hx0 : S.finsuppStrictBound ((b ∘ Equiv.swap 1 2) 0) = maxCoordinateValuation S.finsuppStrictBound c := hball _
    have hx2 : S.finsuppStrictBound ((b ∘ Equiv.swap 1 2) 2) = maxCoordinateValuation S.finsuppStrictBound c := hball _
    rw [hx0, hx2]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [hxNImpl]; exact hDetFinThree_6) h2 (by rw [hEquivSwap_2, hEquivSwap_3]; exact hEps_20) 2
    rw [hEquivSwap_3, hxNImpl, hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ hPowIdentity_762 hsq hE

theorem subEqMul_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ' c 2 - scaledDifferentialMinor D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * coordinateWronskian D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * coordinateWronskian D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem succAboveUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem valuationMapEqOfSubLtEq_2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have h8Impl := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at h8Impl
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h8Impl

theorem maxMaxSelfEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ maxCoordinateValuation v c = v (c 2) := by
  have e := valuationMapEqOfSubLtEq_2 v c h23
  refine ⟨e, ?_⟩
  have h4 : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem equivPermStrictBound_5 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 2) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hxi := (hC0Impl hq).1
  have hX2 := hB.2.2.1
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hEquivEqBy : S.finsuppStrictBound 2 ≤ 1 := hSmallIdentity_2.le
  have hNpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := hNpos.ne'
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hMaxEqBy_28 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    have h := hem
    unfold firstPairValuationRatio at h
    rwa [div_lt_one₀ hNpos] at h
  have h0 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt (le_max_left _ _) hMaxEqBy_28
  have h1 : S.finsuppStrictBound (c 1) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt (le_max_right _ _) hMaxEqBy_28
  have h4 : maxCoordinateValuation S.finsuppStrictBound c = max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) :=
    univEqMax_6
  have hLeTransIdentity_57 : maxCoordinateValuation S.finsuppStrictBound c ≤ max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    by_contra hcon
    have h5 := max_lt hMaxEqBy_28 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have hPowIdentity_128 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hscImpl.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have hValuationIdentity_22 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < S.finsuppStrictBound (c 3 ^ 8) := by
    rcases le_max_iff.mp hLeTransIdentity_57 with h | h
    · have e2 : S.finsuppStrictBound (c 2 ^ 8) = maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have e3Impl : S.finsuppStrictBound (c 3 ^ 8) = S.finsuppStrictBound (c 2 ^ 8) := by
        have h6Impl := Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact hPowIdentity_128)
        rwa [sub_sub_cancel] at h6Impl
      rw [e3Impl, e2]
      exact hPowIdentity_128
    · rw [map_pow, le_antisymm (hle 3) h]
      exact hPowIdentity_128
  have epsInProof_12 := valuationMapEqOfSubLtEq_2 S.finsuppStrictBound c hValuationIdentity_22
  have hc2Impl : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by
    rw [← epsInProof_12, max_self] at hLeTransIdentity_57
    exact le_antisymm (hle 2) hLeTransIdentity_57
  have h0Impl : S.finsuppStrictBound (c 0) < S.finsuppStrictBound (c 2) := by rw [hc2Impl]; exact h0
  have h1Impl : S.finsuppStrictBound (c 1) < S.finsuppStrictBound (c 2) := by rw [hc2Impl]; exact h1
  obtain ⟨-, hd2Impl⟩ := maxMaxSelfEq (S.w d) c (eqOrNeZeroLtIffLt S h0Impl d) (eqOrNeZeroLtIffLt S h1Impl d) (eqOrNeZeroLtIffLt S hValuationIdentity_22 d)
  have hd0Impl : S.w d (c 0) ≠ maxCoordinateValuation (S.w d) c := by rw [hd2Impl]; exact (eqOrNeZeroLtIffLt S h0Impl d).ne
  have hR := hq
  unfold ToMultisetCondition at hR
  rw [ite_eq_left hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have hM0Impl : S.finsuppStrictBound (c 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ inlInr]; exact le_max_left _ _
  have hM1 : S.finsuppStrictBound (c 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ inlInr]; exact le_max_right _ _
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := fun i j => by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hPowBound_94 : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    unfold firstWronskianRatio at hpn
    rw [← div_mul_cancel₀ (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (pow_ne_zero 2 inlInr)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio at hmn
    rw [← div_mul_cancel₀ (S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2)) (pow_ne_zero 3 inlInr)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    exact_mod_cast hφ g
  have h3 : maxCoordinateValuation S.finsuppStrictBound c ^ 3 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := pow_succ' _ 2
  have hPowEqBy_30 : ∀ i j k, S.finsuppStrictBound (c i) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c →
      S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
        S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c)) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (hplImpl j k)
      _ = _ := by rw [h3]; ac_rfl
  have t3Impl : S.finsuppStrictBound ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * coordinateWronskian D c 0 1) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound c) * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) hPowBound_94
      _ = _ := by rw [h3]; ac_rfl
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have h4Impl : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hLeTransIdentity_97 : S.finsuppStrictBound 8 ≤ 1 := by
    rw [h8Impl, h4Impl]
    exact mul_le_one' (mul_le_one' hEquivEqBy hEquivEqBy) hEquivEqBy
  have hdm : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [subEqMul_9 D S.δ0 (S.δ d) φ c, map_mul, h8Impl, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hPowEqBy_30 0 1 3 hM0Impl) (hPowEqBy_30 1 0 3 hM1)) t3Impl
  have hm' : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    have e : scaledDifferentialMinor D (S.δ d) c 2 = scaledDifferentialMinor D S.δ0 c 2 + (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' hLeTransIdentity_97))
  have hsq : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) ≤
      S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) *
        (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    have e : scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2 =
        -(scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) * (scaledDifferentialMinor D S.δ0 c 2 + scaledDifferentialMinor D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have hform : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq]
  have hXE : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp algebraMapInProof_156) ?_)
    rw [← hxi]
    exact hX2
  have hAlgebraMapEqBy_72 : S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ hbig
    rw [h8Impl, h4Impl, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' hEquivEqBy) hXE.le
  have polynomialPadicAlgCl_2 : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) := by
    rw [map_div₀, map_pow, hc2Impl, div_lt_iff₀ (pow_pos hNpos 7)]
    have h6Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 6 = maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := pow_add _ 3 3
    have h7 : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by rw [h6Impl, sq]; ac_rfl
      _ < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) * maxCoordinateValuation S.finsuppStrictBound c ^ 6 :=
          mul_lt_mul_of_pos_right hAlgebraMapEqBy_72 (pow_pos hNpos 6)
      _ = _ := by rw [hform, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have hMatrixIdentity_3 : equivPermLam 0 c = c := rfl
    rw [hMatrixIdentity_3] at polynomialPadicAlgCl_2 ⊢
    have hAevalNeRightNeZeroOfMul : S.w d (c 2) = maxCoordinateValuation (S.w d) c := hd2Impl.symm
    have f1 : ∀ δ, equivPerm_51 D (S.w d) δ c = equivPerm_8 D δ c := fun δ => by
      unfold equivPerm_51
      rw [ite_eq_right hd0Impl, ite_eq_left hAevalNeRightNeZeroOfMul]
    rw [f1, f1]
    have e : equivPerm_8 D S.δ0 c - equivPerm_8 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have hC2NeNonZeroDivisors : c 2 ≠ 0 := hscImpl.ne 2
      unfold equivPerm_8
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) polynomialPadicAlgCl_2
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le h0Impl)]
    exact h0Impl.le
  ·
    have hk2Impl : equivPermLam 2 c = existsFrameFlat c := rfl
    rw [hk2Impl] at polynomialPadicAlgCl_2 ⊢
    have hdA : S.w d (existsFrameFlat c 0) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
      have hA : maxCoordinateValuation (S.w d) (existsFrameFlat c) = maxCoordinateValuation (S.w d) c := finCasesMaxCommEq (S.w d) c 2
      rw [hA]
      exact hd2Impl.symm
    have f1 : ∀ δ, equivPerm_51 D (S.w d) δ (existsFrameFlat c) = equivPerm_6 D δ (existsFrameFlat c) := fun δ => by
      unfold equivPerm_51
      rw [ite_eq_left hdA]
    rw [f1, f1]
    have e : equivPerm_6 D S.δ0 (existsFrameFlat c) - equivPerm_6 D (S.δ d) (existsFrameFlat c) =
        (scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / existsFrameFlat c 0 ^ 7 := by
      unfold equivPerm_6
      rw [succAboveUnfoldEq, succAboveUnfoldEq]
      ring
    rw [e]
    exact polynomialPadicAlgCl_2

theorem mulStrictBound_18 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem powStrictBound_155 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have integralClosureAdjoin : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ integralClosureAdjoin]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ integralClosureAdjoin, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have e3Impl := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) e3Impl)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z hZImpl
    have h3 : M * v B < Y * N * v B := mulStrictBound_18 hY integralClosureAdjoin
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := hZImpl
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le)
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := mulStrictBound_18 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have h6Impl : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have h8Impl := pow_lt_pow_left₀ (not_le.mp h7) zero_le (n := 2) (by norm_num)
      exact absurd h6Impl (not_le.mpr h8Impl)

theorem powStrictBound_113 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := powStrictBound_155 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem addIdentity_1113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 c) 2 =
        4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) ∧
      scaledDifferentialMinor D δ (equivPermLam 3 c) 0 =
        4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) := by
  constructor <;>
  · unfold scaledDifferentialMinor deletedCoordinateMinor
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [equivPermLam, existsFrameFlat, Fin.succAbove, coordinateWronskian, Fin.lt_def]
    left; ring

theorem addLePow_142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (coordinateWronskian D c 1 2) ≤ T) (h1 : v (c 1) * v (coordinateWronskian D c 0 2) ≤ T)
    (h2 : v (c 2) * v (coordinateWronskian D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) -
      4 * (δ' (c 1) * coordinateWronskian D c 0 2 - δ' (c 0) * coordinateWronskian D c 1 2 + δ' (c 2) * coordinateWronskian D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have hidImpl : 4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) -
      4 * (δ' (c 1) * coordinateWronskian D c 0 2 - δ' (c 0) * coordinateWronskian D c 1 2 + δ' (c 2) * coordinateWronskian D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * coordinateWronskian D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 0) := by
    simp only [coordinateWronskian]; ring
  have hPowEqAlgebraMap : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (coordinateWronskian D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (coordinateWronskian D c j k)
        ≤ v 2 * v (c i) * v (coordinateWronskian D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (coordinateWronskian D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [hidImpl, map_mul, hPowEqAlgebraMap]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem maxUnfoldEq {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < maxCoordinateValuation u c)
    (h1 : u (c 1) < maxCoordinateValuation u c) : u (c 2) = maxCoordinateValuation u c ∧ u (c 3) = maxCoordinateValuation u c := by
  have hN : maxCoordinateValuation u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold maxCoordinateValuation; exact univEqMax_6
  have h23 : max (u (c 2)) (u (c 3)) = maxCoordinateValuation u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have hsmImpl : u (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le (by norm_num)
  have hEps_15 : u (c 2) = u (c 3) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [this, ← hm, h23] at hsmImpl; exact lt_irrefl _ hsmImpl
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [this, ← hm, h23] at hsmImpl; exact lt_irrefl _ hsmImpl
  rw [← hEps_15, max_self] at h23
  exact ⟨h23, hEps_15 ▸ h23⟩

theorem powBoundInProof_1445 (w2Impl em maxWronskianRatio N c1 t P : Γ) (hw : w2Impl ≤ 1) (hc1 : c1 ≤ em * N)
    (hC1LeN : c1 ≤ N) (ht : t ≤ w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) (hP : P ≤ maxWronskianRatio * (em * maxWronskianRatio) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have hOneBound_37 : w2Impl ^ 4 ≤ 1 := pow_le_one₀ zero_le hw
  have hw2Impl : w2Impl ^ 2 ≤ 1 := pow_le_one₀ zero_le hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * N := by gcongr
      _ = w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 * w2Impl ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have hc7 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 *
          (maxWronskianRatio * (em * maxWronskianRatio) * N ^ 13) * N ^ 2 := by gcongr
      _ = (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * w2Impl ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
end OfLexInjMaxMulMulLeftTheory_2
end submoduleInProof_372
end Arithmetic.FourTermEighthPowers
end
end
