import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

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

def submoduleInProof_673 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem primrecSuccBound_8 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (hle : γ ≤ γ') : primrecSucc γ' ≤ primrecSucc γ := by
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dite_eq_right h0] at hl ⊢
  rw [dite_eq_right h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem unfoldPrimrecSuccEq_2 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (ho : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dite_eq_right h0, dite_eq_right h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem valuationNeZeroIffEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.finsuppStrictBound g) : ∀ d, S.w d g = S.finsuppStrictBound g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have hn0Impl : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ primrecSucc (S.w e g) := by
    intro e
    have := primrecSuccBound_8 (hn e) hn0Impl (S.size e g) (h e)
    rw [S.hPrimrecSuccEqZero g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => primrecSucc (S.w e g) := S.fin g
  have hzeroImpl : primrecSucc (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact unfoldPrimrecSuccEq_2 (hn d) hn0Impl (S.size d g) (by rw [hzeroImpl, S.hPrimrecSuccEqZero g])

theorem oneStrictBound_121 {γ : Γ} (h : logLeNatAbs γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [logLeNatAbs] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [logLeNatAbs, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem valueNeg_11 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) (h : γ < 1) : logLeNatAbs γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [logLeNatAbs, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [primrecSucc, h0]
    rw [e] at subgroupZMod_3
    exact neg_eq_zero.mp subgroupZMod_3
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem zeroLtIffValuationLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.finsuppStrictBound y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have distInProof_13 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using distInProof_13
  have hg : S.finsuppStrictBound (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.finsuppStrictBound (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := valueNeg_11 hg0 (S.hPrimrecSuccEqZero _) hg
  rw [← S.size d] at hlg
  have hd := oneStrictBound_121 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ distInProof_13).mp hd

theorem maxIdentity_180 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem oneIdentity_346 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) :
    firstPairValuationRatio (S.w d) c < 1 ∧ firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
  have inlInr : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [maxIdentity_180]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    have h : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ inlInr).mp hem
    rw [maxIdentity_180] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, hjle⟩ : ∃ j, S.finsuppStrictBound (c j) = max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hd0Impl := zeroLtIffValuationLt S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) h01Impl)
  have hd1Impl := zeroLtIffValuationLt S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) h01Impl)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt hd0Impl hd1Impl) (hjle _)
  have hNdImpl : maxCoordinateValuation (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [maxIdentity_180, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold firstPairValuationRatio
    rw [hNdImpl]
    exact (div_lt_one₀ hpos).mpr hlt
  · have valuationCondition_95 : maxCoordinateValuation (S.w d) (existsFrameFlat c) = maxCoordinateValuation (S.w d) c := by
      rw [maxIdentity_180, maxIdentity_180 (S.w d) c, max_comm]
      simp [existsFrameFlat]
    unfold firstPairValuationRatio
    rw [valuationCondition_95, hNdImpl]
    simp only [existsFrameFlat]
    exact div_self hpos.ne'


theorem algebraMapInProof_140 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      (firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := zeroLtIffValuationLt S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, residueEqZero_2, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, residueEqZero_2, fun hem => ?_⟩
  by_contra hNeInProof
  have hacc : ∀ b : Fin 4 → F, existsFrameFlat (existsFrameFlat b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have hotherImpl : resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a) =
      existsFrameFlat (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [resultantIffRoots, hacc] at hNeInProof ⊢
  have aevalElim_16 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw0 S.subgroupEquivIdentity hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := oneIdentity_346 S d (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) aevalElim_16.ne hem
  have hR : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a))) := by
    rw [← hotherImpl]; exact hs'
  unfold ToMultisetCondition at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem ofLexIdentity_24 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logLeNatAbs; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_12 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold primrecSucc; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem xLtY_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem withZeroNeZeroIffExistsLe_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem withZeroNeZeroIffExistsLt_8 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24]
  rw [primrecSuccEqOfLex_12, primrecSuccEqOfLex_12, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem mulEqAdd_76 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_24, ofLexIdentity_24, ofLexIdentity_24,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem powEqMul_93 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, ofLexIdentity_24]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_76 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem maxIdentity_192 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (withZeroNeZeroIffExistsLe_2 hx hy h)]
  · rw [max_eq_left h, max_eq_left (withZeroNeZeroIffExistsLe_2 hy hx h)]

theorem minIdentity_19 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (min x y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (withZeroNeZeroIffExistsLe_2 hx hy h)]
  · rw [min_eq_right h, min_eq_right (withZeroNeZeroIffExistsLe_2 hy hx h)]

theorem minPosInProof_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem powIffEquivPerm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    eighthPowerGapRatio w b < smallerPairValuationRatio w b ^ 8 ↔
      w (eighthPowerDifference b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < maxCoordinateValuation w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold eighthPowerGapRatio smallerPairValuationRatio
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem minIdentity_18 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    logLeNatAbs (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (logLeNatAbs (w (b 0))) (logLeNatAbs (w (b 1)))) (max (logLeNatAbs (w (b 2))) (logLeNatAbs (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [minIdentity_19, maxIdentity_192 (h 0) (h 1), maxIdentity_192 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem powStrictBound_70 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8)
    (d : S.Dir) : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (minPosInProof_3 w b hb))
  rw [powIffEquivPerm _ b hb] at h ⊢
  by_cases hbe : eighthPowerDifference b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.finsuppStrictBound (eighthPowerDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (eighthPowerDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) =
      S.finsuppStrictBound (b i) := by
    rcases max_choice (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h1 | h1 <;>
    rcases max_choice (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : primrecSucc (S.finsuppStrictBound (eighthPowerDifference b)) =
      primrecSucc (min (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  have hM0Impl : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (minPosInProof_3 w b hb)
  have hl := withZeroNeZeroIffExistsLt_8 h0 (hM _) ho h
  apply xLtY_5 hd (hM _)
  rw [powEqMul_93 (hM0Impl _), minIdentity_18 _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem withZeroNeZeroIffExistsLt_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [logLeNatAbs, logLeNatAbs, dite_eq_right h, dite_eq_right h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem withZeroNeZeroIffExistsLt_9 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [primrecSucc, primrecSucc, dite_eq_right h, dite_eq_right h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [logLeNatAbs, logLeNatAbs, dite_eq_right h, dite_eq_right h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem neZeroIffSizeLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  apply withZeroNeZeroIffExistsLt_5 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact withZeroNeZeroIffExistsLt_9 (S.finsuppStrictBound.ne_zero_iff.mpr hx) (S.finsuppStrictBound.ne_zero_iff.mpr hy)
    ((S.hPrimrecSuccEqZero x).trans (S.hPrimrecSuccEqZero y).symm) h

theorem keyLinearCombinationEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [v.map_sub_eq_of_lt_right h8Impl, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [v.map_sub_eq_of_lt_left h8Impl, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem neZeroIffLtOfLtOfLeEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (d : S.Dir) :
    S.w d (c 3) = maxCoordinateValuation (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.finsuppStrictBound (c j) ≠ 0 := fun j => S.finsuppStrictBound.ne_zero_iff.mpr (hc j)
  have hnA : 0 < maxCoordinateValuation S.finsuppStrictBound c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 3))
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    have h := hem
    rw [firstPairValuationRatio] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : maxCoordinateValuation S.finsuppStrictBound c ≤
      max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) := by
    unfold maxCoordinateValuation
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := keyLinearCombinationEq S.finsuppStrictBound c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have analyticAtInProof : S.w d (c 0) < S.w d (c 3) :=
    neZeroIffSizeLt S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    neZeroIffSizeLt S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := keyLinearCombinationEq (S.w d) c heq (lt_of_lt_of_le analyticAtInProof (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact analyticAtInProof.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem uIdentity_27 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem ofLexIdentity_20 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_16 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulEqAdd_118 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [← WithZero.coe_mul, ofLexIdentity_20, ofLexIdentity_20, ofLexIdentity_20,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem uIdentityWithZeroEq {γ : Γ} (h : γ ≠ 0) : logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  rw [← WithZero.coe_inv, ofLexIdentity_20, ofLexIdentity_20, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem subIdentity_194 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ / γ') = logLeNatAbs γ - logLeNatAbs γ' := by
  rw [div_eq_mul_inv, mulEqAdd_118 h (inv_ne_zero h'), uIdentityWithZeroEq h',
    sub_eq_add_neg]

theorem powEqMul_76 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, ofLexIdentity_20]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_118 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem uIdentityWithZeroLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem uIdentityWithZeroLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem uIdentityNegInjLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hl : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20]
  rw [primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem maxIdentity_272 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (max γ γ') = max (logLeNatAbs γ) (logLeNatAbs γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (uIdentityWithZeroLe h h' hl)]
  · rw [max_eq_left hl, max_eq_left (uIdentityWithZeroLe h' h hl)]

theorem minIdentity_10 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (min γ γ') = min (logLeNatAbs γ) (logLeNatAbs γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (uIdentityWithZeroLe h h' hl)]
  · rw [min_eq_right hl, min_eq_right (uIdentityWithZeroLe h' h hl)]

theorem valueEqZero_1304 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_20]
  rfl

theorem primrecSuccEqZero_164 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex_16]
  rfl

theorem primrecSuccIdentity_230 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem primrecSuccIdentity_92 {γ : Γ} (h : γ ≠ 0) : primrecSucc γ⁻¹ = -primrecSucc γ := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  rw [← WithZero.coe_inv, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem primrecSuccEqZero_165 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0)
    (ho' : primrecSucc γ' = 0) : primrecSucc (γ / γ') = 0 := by
  rw [div_eq_mul_inv, primrecSuccIdentity_230 h (inv_ne_zero h'), primrecSuccIdentity_92 h', ho, ho']
  rfl

theorem primrecSuccEqZero_41 {γ : Γ} (h : γ ≠ 0) (ho : primrecSucc γ = 0) (n : ℕ) : primrecSucc (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, primrecSuccEqZero_164]
  | succ n ih => rw [pow_succ, primrecSuccIdentity_230 (pow_ne_zero n h) h, ih, ho]; rfl

theorem primrecSuccEqZero_56 {γ γ' : Γ} (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    primrecSucc (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_59 {γ γ' : Γ} (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    primrecSucc (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem maxNeZero_2 {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem minNeZero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem mulEqAdd_108 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeNatAbs (w (x * y)) = logLeNatAbs (w x) + logLeNatAbs (w y) := by
  rw [map_mul, mulEqAdd_118 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem subIdentity_241 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeNatAbs (w (x / y)) = logLeNatAbs (w x) - logLeNatAbs (w y) := by
  rw [map_div₀, subIdentity_194 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem powEqMul_116 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : logLeNatAbs (w (x ^ n)) = n * logLeNatAbs (w x) := by
  rw [map_pow, powEqMul_76 ((Valuation.ne_zero_iff w).2 hx)]

theorem maxIdentity_121 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]


theorem maxIdentityMaxCommEq_3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_121, maxIdentity_121]
  exact max_comm _ _

theorem powIdentity_1151 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  ring

theorem lamIdentity_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam coordinateWronskian
  field_simp


theorem equivPermIdentity_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) + 2 ^ 3 * (coordinateWronskian D c 3 1 / (c 1 * c 3)) := by
  unfold eighthPowerDifference
  rw [Derivation.leibniz_div, map_sub, powIdentity_1151, powIdentity_1151,
    powIdentity_1151]
  simp only [smul_eq_mul]
  unfold coordinateWronskian
  field_simp
  ring

theorem equivPermIdentity_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : eighthPowerDifference c ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * coordinateWronskian D c 3 2 / (c 3 * eighthPowerDifference c) := by
  have e : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, powIdentity_1151, powIdentity_1151]
  simp only [smul_eq_mul]
  unfold coordinateWronskian
  field_simp
  ring

theorem symbolEqMul_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  ring

theorem mulBoundInProof_351 {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem eNeMax {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (h2 : (2 : F) ≠ 0) (hw2Impl : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : eighthPowerDifference c ≠ 0) (hp : coordinateWronskian D c 0 1 ≠ 0) (hp' : coordinateWronskian D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : ToMultisetCondition D w δ c) (hz : maxNonnegative_3 D w δ c = X ^ 2) (hI : eighthPowerGapRatio w c < smallerPairValuationRatio w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (coordinateWronskian D c i j) ≤ E) ∧
      max (logLeNatAbs (w (coordinateWronskian D c 0 1))) (logLeNatAbs (w (coordinateWronskian D c 2 3))) + logLeNatAbs E - 4 * logLeNatAbs (maxCoordinateValuation w c) ≤ logLeNatAbs X ∧
      2 * logLeNatAbs E + logLeNatAbs (w (eighthPowerDifference c)) - 6 * logLeNatAbs (maxCoordinateValuation w c) -
        6 * min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1)))) (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) <
        logLeNatAbs X ∧
      logLeNatAbs (w (eighthPowerDifference c)) <
        8 * min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1)))) (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) := by
  have hvImpl : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) :=
    ⟨_, rfl⟩
  have hEle : ∀ i j, w (coordinateWronskian D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : E ≠ 0 := by
    intro h
    have := hEle 0 1
    rw [h] at this
    exact hvImpl hp (le_antisymm this zero_le)
  have hM0Impl : max (w (c 0)) (w (c 1)) ≠ 0 := maxNeZero_2 (hvImpl (hc 0))
  have inlInr : max (w (c 2)) (w (c 3)) ≠ 0 := maxNeZero_2 (hvImpl (hc 2))
  have hMaxIdentity_50 : logLeNatAbs (max (w (c 0)) (w (c 1))) = max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) :=
    maxIdentity_272 (hvImpl (hc 0)) (hvImpl (hc 1))
  have hMaxIdentity_49 : logLeNatAbs (max (w (c 2)) (w (c 3))) = max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))) :=
    maxIdentity_272 (hvImpl (hc 2)) (hvImpl (hc 3))
  have hOrderOfEqP : primrecSucc (max (w (c 0)) (w (c 1))) = 0 := primrecSuccEqZero_56 (subgroupZMod_3 _) (subgroupZMod_3 _)
  have hNo : primrecSucc (max (w (c 2)) (w (c 3))) = 0 := primrecSuccEqZero_56 (subgroupZMod_3 _) (subgroupZMod_3 _)
  have hT : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    maxIdentity_121 w c
  have hT0Impl : maxCoordinateValuation w c ≠ 0 := by rw [hT]; exact maxNeZero_2 hM0Impl
  have isOpenInProof_32 : primrecSucc (maxCoordinateValuation w c) = 0 := by rw [hT]; exact primrecSuccEqZero_56 hOrderOfEqP hNo
  have hMaxIdentity_39 : logLeNatAbs (maxCoordinateValuation w c) = max (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
      (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) := by
    rw [hT, maxIdentity_272 hM0Impl inlInr, hMaxIdentity_50, hMaxIdentity_49]
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := by
    unfold maxWronskianRatio; rw [← hE]; exact div_ne_zero hE0 (pow_ne_zero _ hT0Impl)
  have hep : logLeNatAbs (maxWronskianRatio D w c) = logLeNatAbs E - 2 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold maxWronskianRatio
    rw [← hE, subIdentity_194 hE0 (pow_ne_zero _ hT0Impl), powEqMul_76 hT0Impl]
    push_cast; ring
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D w c ≠ 0 := by
    unfold pairedWronskianRatio; exact div_ne_zero (maxNeZero_2 (hvImpl hp)) (pow_ne_zero _ hT0Impl)
  have hnn : logLeNatAbs (pairedWronskianRatio D w c) =
      max (logLeNatAbs (w (coordinateWronskian D c 0 1))) (logLeNatAbs (w (coordinateWronskian D c 2 3))) - 2 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold pairedWronskianRatio
    rw [subIdentity_194 (maxNeZero_2 (hvImpl hp)) (pow_ne_zero _ hT0Impl),
      maxIdentity_272 (hvImpl hp) (hvImpl hp'), powEqMul_76 hT0Impl]
    push_cast; ring
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by unfold eighthPowerGapRatio; exact div_ne_zero (hvImpl hbe) (pow_ne_zero _ hT0Impl)
  have hnb : logLeNatAbs (eighthPowerGapRatio w c) = logLeNatAbs (w (eighthPowerDifference c)) - 8 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold eighthPowerGapRatio
    rw [subIdentity_194 (hvImpl hbe) (pow_ne_zero _ hT0Impl), powEqMul_76 hT0Impl]
    push_cast; ring
  have hPrimrecSuccIdentity_35 : primrecSucc (eighthPowerGapRatio w c) = 0 := by
    unfold eighthPowerGapRatio
    exact primrecSuccEqZero_165 (hvImpl hbe) (pow_ne_zero _ hT0Impl) (subgroupZMod_3 _)
      (primrecSuccEqZero_41 hT0Impl isOpenInProof_32 _)
  have hScNeZero : smallerPairValuationRatio w c ≠ 0 := by
    unfold smallerPairValuationRatio; exact div_ne_zero (minNeZero hM0Impl inlInr) hT0Impl
  have hPrimrecSuccIdentity_15 : primrecSucc (smallerPairValuationRatio w c) = 0 := by
    unfold smallerPairValuationRatio
    exact primrecSuccEqZero_165 (minNeZero hM0Impl inlInr) hT0Impl
      (primrecSuccEqZero_59 hOrderOfEqP hNo) isOpenInProof_32
  have hscImpl : logLeNatAbs (smallerPairValuationRatio w c) = min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
      (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) - logLeNatAbs (maxCoordinateValuation w c) := by
    unfold smallerPairValuationRatio
    rw [subIdentity_194 (minNeZero hM0Impl inlInr) hT0Impl,
      minIdentity_10 hM0Impl inlInr, hMaxIdentity_50, hMaxIdentity_49]
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by unfold firstPairValuationRatio; exact div_ne_zero hM0Impl hT0Impl
  have hPrimrecSuccEqUnfold : primrecSucc (firstPairValuationRatio w c) = 0 := by unfold firstPairValuationRatio; exact primrecSuccEqZero_165 hM0Impl hT0Impl hOrderOfEqP isOpenInProof_32
  have hMaxIdentity_59 : logLeNatAbs (firstPairValuationRatio w c) = max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) - logLeNatAbs (maxCoordinateValuation w c) := by
    unfold firstPairValuationRatio; rw [subIdentity_194 hM0Impl hT0Impl, hMaxIdentity_50]
  have hem : logLeNatAbs (firstPairValuationRatio w c) = logLeNatAbs (smallerPairValuationRatio w c) := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · have h1 := uIdentityNegInjLt hEmNeZero one_ne_zero (by rw [hPrimrecSuccEqUnfold, primrecSuccEqZero_164]) h
      rw [valueEqZero_1304, hMaxIdentity_59, hMaxIdentity_39] at h1
      rw [hMaxIdentity_59, hscImpl, hMaxIdentity_39]
      rcases le_total (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
        (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ firstPairValuationRatio w c := not_lt.1 h
      have h1Impl := uIdentityWithZeroLe one_ne_zero hEmNeZero h1
      rw [valueEqZero_1304, hMaxIdentity_59, hMaxIdentity_39] at h1Impl
      have hSingleIdentityDivisibility : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
        unfold firstPairValuationRatio; rw [maxIdentityMaxCommEq_3]; rfl
      have h3 := congrArg logLeNatAbs (hR.1)
      rw [hSingleIdentityDivisibility, valueEqZero_1304, subIdentity_194 inlInr hT0Impl, hMaxIdentity_49, hMaxIdentity_39] at h3
      rw [hMaxIdentity_59, hscImpl, hMaxIdentity_39]
      have hAB : max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) ≤ max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))) := by
        have := le_max_left (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
          (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have hClosedBallMembership : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have hle1 : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
  have hle2 : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have i1Impl := uIdentityWithZeroLe (pow_ne_zero 2 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27)) hClosedBallMembership hle1
  rw [powEqMul_76 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27), powEqMul_76 hX,
    mulEqAdd_118 hNonnegativeNeDivNeZero hValueNeZero_27, hnn, hep] at i1Impl
  have hOneBound_37 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact hvImpl (pow_ne_zero _ h2)
  have hByIdentity_819 : logLeNatAbs (w 2) < 0 := by
    have := uIdentityNegInjLt (hvImpl h2) one_ne_zero (by rw [subgroupZMod_3, primrecSuccEqZero_164]) hw2Impl
    rwa [valueEqZero_1304] at this
  have hMulIdentity_360 : logLeNatAbs (w 4) = 2 * logLeNatAbs (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, powEqMul_116 w h2]; push_cast; ring
  have hq0Impl : w 4 * firstPairValuationRatio w c ^ 8 ≠ 0 := mul_ne_zero hOneBound_37 (pow_ne_zero _ hEmNeZero)
  have hI' := uIdentityNegInjLt hNbNonneg (pow_ne_zero 8 hScNeZero)
    (by rw [hPrimrecSuccIdentity_35, primrecSuccEqZero_41 hScNeZero hPrimrecSuccIdentity_15]) hI
  rw [powEqMul_76 hScNeZero] at hI'
  push_cast at hI'
  have hmxImpl : logLeNatAbs (max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8)) < 8 * logLeNatAbs (smallerPairValuationRatio w c) := by
    rw [maxIdentity_272 hNbNonneg hq0Impl, mulEqAdd_118 hOneBound_37 (pow_ne_zero _ hEmNeZero),
      powEqMul_76 hEmNeZero, hem, hMulIdentity_360]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : weightedWronskianRatio D w c ≠ 0 := by
    unfold weightedWronskianRatio
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg))
  have i2Impl := uIdentityWithZeroLe hp0 hClosedBallMembership hle2
  unfold weightedWronskianRatio at i2Impl
  rw [subIdentity_194 (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg)),
    mulEqAdd_118 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg),
    mulEqAdd_118 (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg),
    powEqMul_76 hValueNeZero_27, powEqMul_76 hNbNonneg, powEqMul_76 hEmNeZero,
    powEqMul_76 hX, hem, hep, hnb] at i2Impl
  rw [hscImpl] at hmxImpl hI'
  rw [hscImpl] at i2Impl
  rw [hnb] at hI'
  push_cast at i1Impl i2Impl
  refine ⟨E, hE0, hEle, by linarith, by linarith, by linarith⟩

theorem subLtX_3 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) (d : S.Dir) :
    S.w d (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have arithmeticLevelSeven_35 : SubMatrixRelEqCases D b := by
    rw [hb]; exact (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, false)).1
  obtain ⟨heq, hNeInProof, hoff, dirInProof_11⟩ := arithmeticLevelSeven_35
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := htop.1.2.1
  have hvImpl : ∀ {x : F}, x ≠ 0 → S.finsuppStrictBound x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have subgroupZMod_3 := S.hPrimrecSuccEqZero
  have hByIdentity_819 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := uIdentityNegInjLt (hvImpl h2) one_ne_zero (by rw [subgroupZMod_3, primrecSuccEqZero_164]) hw2Impl
    rwa [valueEqZero_1304] at this
  have hcomImpl : ∃ E : Γ, E ≠ 0 ∧ S.finsuppStrictBound (coordinateWronskian D b 3 1) ≤ E ∧
      max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3))) + logLeNatAbs E - 4 * logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) ≤
        logLeNatAbs X ∧
      2 * logLeNatAbs E + logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) - 6 * logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) -
        6 * min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
          (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) < logLeNatAbs X ∧
      logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) < 8 * min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
               (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) := by
    obtain ⟨s, hRs, hZs, -⟩ := hfull.1
    cases s
    · obtain ⟨E, hE0, hEle, c1, c2, c3Impl⟩ := eNeMax D S.finsuppStrictBound S.δ0 b X subgroupZMod_3 h2 hw2Impl hNeInProof hbe
        (dirInProof_11 0 1 (by decide)) (dirInProof_11 2 3 (by decide)) hX hRs hZs hI
      exact ⟨E, hE0, hEle 3 1, c1, c2, c3Impl⟩
    · have hEquivPermIdentity_11 : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have hSymbol_21 : eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat b) = eighthPowerGapRatio S.finsuppStrictBound b := by
        unfold eighthPowerGapRatio; rw [hEquivPermIdentity_11, maxIdentityMaxCommEq_3]
      have hSymbol_47 : smallerPairValuationRatio S.finsuppStrictBound (existsFrameFlat b) = smallerPairValuationRatio S.finsuppStrictBound b := by
        unfold smallerPairValuationRatio; rw [maxIdentityMaxCommEq_3, min_comm]; rfl
      obtain ⟨E, hE0, hEle, c1, c2, c3Impl⟩ := eNeMax D S.finsuppStrictBound S.δ0 (existsFrameFlat b) X subgroupZMod_3 h2
        hw2Impl (fun j => by fin_cases j <;> exact hNeInProof _) (hEquivPermIdentity_11 ▸ hbe)
        (dirInProof_11 2 3 (by decide)) (dirInProof_11 0 1 (by decide)) hX hRs hZs
        (by rw [hSymbol_21, hSymbol_47]; exact hI)
      have e1 : max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) 2 3))) =
          max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3))) := max_comm _ _
      have e2 : min (max (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 0))) (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 1))))
          (max (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 2))) (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 3)))) =
          min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
            (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) := min_comm _ _
      rw [e1, maxIdentityMaxCommEq_3] at c1
      rw [e2, maxIdentityMaxCommEq_3, hEquivPermIdentity_11] at c2
      rw [e2, hEquivPermIdentity_11] at c3Impl
      exact ⟨E, hE0, hEle 1 3, c1, c2, c3Impl⟩
  obtain ⟨E, hE0, hSymbol_67, c1, c2, c3Impl⟩ := hcomImpl
  have hAddMemL : logLeNatAbs (S.finsuppStrictBound (b 0)) = logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.finsuppStrictBound (b 0 ^ 8) < S.finsuppStrictBound (b 1 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 0))) (hvImpl (pow_ne_zero _ (hNeInProof 1)))
          (by rw [powEqMul_116 _ (hNeInProof 0), powEqMul_116 _ (hNeInProof 1)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 1)] at e
      push_cast at e
      have hm := min_le_left (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_right hlt.le
      have : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) = 8 * logLeNatAbs (S.finsuppStrictBound (b 1)) := e
      linarith
    · have hw : S.finsuppStrictBound (b 1 ^ 8) < S.finsuppStrictBound (b 0 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 1))) (hvImpl (pow_ne_zero _ (hNeInProof 0)))
          (by rw [powEqMul_116 _ (hNeInProof 0), powEqMul_116 _ (hNeInProof 1)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 0)] at e
      push_cast at e
      have hm := min_le_left (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_left hlt.le
      have : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) = 8 * logLeNatAbs (S.finsuppStrictBound (b 0)) := e
      linarith
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have hSymbol_43 : logLeNatAbs (S.finsuppStrictBound (b 2)) = logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.finsuppStrictBound (b 2 ^ 8) < S.finsuppStrictBound (b 3 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 2))) (hvImpl (pow_ne_zero _ (hNeInProof 3)))
          (by rw [powEqMul_116 _ (hNeInProof 2), powEqMul_116 _ (hNeInProof 3)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 3), ← hPowEqLtOfLeOfNe] at e
      push_cast at e
      have hm := min_le_right (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_right hlt.le
      linarith
    · have hw : S.finsuppStrictBound (b 3 ^ 8) < S.finsuppStrictBound (b 2 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 3))) (hvImpl (pow_ne_zero _ (hNeInProof 2)))
          (by rw [powEqMul_116 _ (hNeInProof 2), powEqMul_116 _ (hNeInProof 3)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 2), ← hPowEqLtOfLeOfNe] at e
      push_cast at e
      have hm := min_le_right (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_left hlt.le
      linarith
  have hτ : logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) = max (logLeNatAbs (S.finsuppStrictBound (b 1))) (logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [maxIdentity_121, maxIdentity_272 (maxNeZero_2 (hvImpl (hNeInProof 0)))
      (maxNeZero_2 (hvImpl (hNeInProof 2))), maxIdentity_272 (hvImpl (hNeInProof 0)) (hvImpl (hNeInProof 1)),
      maxIdentity_272 (hvImpl (hNeInProof 2)) (hvImpl (hNeInProof 3)), hAddMemL, hSymbol_43, max_self, max_self]
  rw [hAddMemL, hSymbol_43, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (logLeNatAbs (S.finsuppStrictBound (b 1))) (logLeNatAbs (S.finsuppStrictBound (b 3)))
  have hε : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) ≤ logLeNatAbs E :=
    uIdentityWithZeroLe (hvImpl (dirInProof_11 3 1 (by decide))) hE0 hSymbol_67
  have hPowBound_93 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) := by
    rw [show coordinateWronskian D b 2 3 = -coordinateWronskian D b 3 2 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hEvalDistinct_3 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 1 0)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1)) := by
    rw [show coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hLamNonneg_2 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (dirInProof_11 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hlam : logLeNatAbs (S.finsuppStrictBound (lam D b)) =
      logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) - logLeNatAbs (S.finsuppStrictBound (b 1)) - logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    unfold lam
    rw [subIdentity_241 _ (dirInProof_11 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3)),
      mulEqAdd_108 _ (hNeInProof 1) (hNeInProof 3)]
    ring
  have hm1 := le_max_left (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)))
  have hm2Impl := le_max_right (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)))
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hb2 := hNeInProof 2
  have coeffInProof_53 := hNeInProof 3
  have hSymbol_8 := dirInProof_11 3 1 (by decide)
  have hCase_4 := dirInProof_11 3 2 (by decide)
  have hSymbol_23 := dirInProof_11 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.finsuppStrictBound (S.δ d x - S.δ0 x - φ * D x) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ coeffInProof_53)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 coeffInProof_53
  have hdiff : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b =
      eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
          (eighthPowerDifference b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) := by
    have e : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold equivPermLam_2; ring
    rw [e, symbolEqMul_10 D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have hmainImpl : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hg (he _)) ?_
      rw [lamIdentity_110 D b hb1 coeffInProof_53]
      apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53])) hX
      simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53]) only [mulEqAdd_108,
        subIdentity_241, powEqMul_116]
      push_cast
      linarith
    · rcases le_total (logLeNatAbs (S.finsuppStrictBound (b 3))) (logLeNatAbs (S.finsuppStrictBound (b 1))) with hle | hle
      · have hMaxEqLeftIdentity_2 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [equivPermIdentity_47 D b coeffInProof_53 heq hbe]
        refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
        apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb2, hCase_4])) hX
        simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb2, hCase_4]) only [mulEqAdd_108,
          subIdentity_241, powEqMul_116]
        push_cast
        linarith
      · have hMaxEqLeftIdentity_2 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [equivPermIdentity_30 D b hb1 coeffInProof_53 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
          apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb0Impl, hSymbol_23])) hX
          simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb0Impl, hSymbol_23]) only
            [mulEqAdd_108, subIdentity_241, powEqMul_116]
          push_cast
          linarith
        · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
          apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hSymbol_8])) hX
          simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hSymbol_8]) only
            [mulEqAdd_108, subIdentity_241, powEqMul_116]
          push_cast
          linarith
  by_cases hd0Impl : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = 0
  · rw [hd0Impl, map_zero]; exact zero_lt_iff.2 hX
  · apply uIdentityWithZeroLt ((Valuation.ne_zero_iff _).2 hd0Impl) hX
    rw [S.size]
    exact uIdentityNegInjLt (hvImpl hd0Impl) hX (by rw [subgroupZMod_3, hPrimrecSuccEqZero_3]) hmainImpl

theorem ofLexIdentity_5 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_2 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulEqAdd_146 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_5, ofLexIdentity_5, ofLexIdentity_5, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem withZeroNeZeroIffExistsEq_3 {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, ofLexIdentity_5, ofLexIdentity_5, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem subIdentity_263 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  rw [div_eq_mul_inv, mulEqAdd_146 hx (inv_ne_zero hy), withZeroNeZeroIffExistsEq_3 hy]; ring

theorem powEqMul_97 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, ofLexIdentity_5]; simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_146 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem withZeroNeZeroIffExistsLe_6 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem xLtY_8 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem withZeroNeZeroIffExistsLt_15 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5]
  rw [primrecSuccEqOfLex_2, primrecSuccEqOfLex_2] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem mulBoundInProof_375 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem mulOneValuationLe_3 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem powBoundInProof_1236 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulOneValuationLe_3 ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (mulBoundInProof_375 ap (pow_ne_zero _ hh) hh) ih

theorem symbolEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (hH1NeZero : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have lamInProof_79 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst lamInProof_79
  field_simp
  ring

theorem subLeMax_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (equivPermLam_2 D δ (existsFrameFlat b) - equivPermLam_2 D δ b) ≤
      max (w (eighthPowerDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (eighthPowerDifference b * lam D b * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have b1Impl := hb 1
  have b3Impl := hb 3
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have hLamLeA : lam D (existsFrameFlat b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ b3Impl)
  have hH1NeZero : b 1 / b 3 ≠ 0 := div_ne_zero b1Impl b3Impl
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero b3Impl b1Impl
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : eighthPowerDifference b / b 1 ^ 8 = eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : equivPermLam_2 D δ (existsFrameFlat b) = eighthPowerDifference b * (-lam D b) *
      symbol D δ (eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show eighthPowerDifference (existsFrameFlat b) * lam D (existsFrameFlat b) * symbol D δ (eighthPowerDifference (existsFrameFlat b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [hEquivPermIdentity_4, hLamLeA, hg2]
  have eB : equivPermLam_2 D δ b = eighthPowerDifference b * lam D b * symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : equivPermLam_2 D δ (existsFrameFlat b) - equivPermLam_2 D δ b = -(eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, symbolEqPow_2 D δ hg1 hH1NeZero h2n hm]
  set g1 := eighthPowerDifference b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := eighthPowerDifference b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set T2Impl := eighthPowerDifference b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact mulBoundInProof_375 ap h2n hH1NeZero)
      (mulOneValuationLe_3 ap)
  have he2Impl : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact mulBoundInProof_375 ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact powBoundInProof_1236 ap h2n 8)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - T2Impl * (e1 / 2)) := by
    simp only [T1, T2Impl]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he2Impl)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem equivPermIdentity_24 {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem valueEqZero_1187 : logLeNatAbs (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, ofLexIdentity_5]; simp

theorem mulEqAdd_77 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : logLeNatAbs (w (g * h)) = logLeNatAbs (w g) + logLeNatAbs (w h) := by
  rw [map_mul]
  exact mulEqAdd_146 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem subIdentity_304 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : logLeNatAbs (w (g / h)) = logLeNatAbs (w g) - logLeNatAbs (w h) := by
  rw [map_div₀]
  exact subIdentity_263 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem powEqMul_100 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : logLeNatAbs (w (g ^ n)) = n * logLeNatAbs (w g) := by
  rw [map_pow]
  exact powEqMul_97 ((Valuation.ne_zero_iff _).2 hg) n

theorem maxIdentity_255 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem valuationNeZeroIffLt_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h :=
  xLtY_8 ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact withZeroNeZeroIffExistsLt_15 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt)

theorem maxInProof_108 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → firstPairValuationRatio w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → firstPairValuationRatio w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold firstPairValuationRatio
  rw [maxIdentity_255]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem subLtX_2 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) (d : S.Dir) (hd : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat b)) :
    S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : SubMatrixRelEqCases D b := by
    have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hz' ha (i, false)).1
    rw [hb]; simpa [subMemSubmodule, resultantIffRoots] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have hbnImpl := aevalElim_16.ne
  have heq := aevalElim_16.eq
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 aevalElim_16.off.1
  have hClosedBallMembership : X ≠ 0 := htop.1.1
  have hNeInProof : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have hbbImpl : existsFrameFlat (existsFrameFlat b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound b < 1
  · exfalso
    have h1 : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) < max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) := by
      by_contra hc
      rw [(maxInProof_108 S.finsuppStrictBound b (hbnImpl 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have hd1Impl : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (valuationNeZeroIffLt_6 S d (hbnImpl 0) (hbnImpl 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (valuationNeZeroIffLt_6 S d (hbnImpl 1) (hbnImpl 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (valuationNeZeroIffLt_6 S d (hbnImpl 0) (hbnImpl 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (valuationNeZeroIffLt_6 S d (hbnImpl 1) (hbnImpl 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : firstPairValuationRatio (S.w d) (existsFrameFlat b) = 1 := (maxInProof_108 (S.w d) (existsFrameFlat b) (hbnImpl 2)).2 hd1Impl.le
    have hB : firstPairValuationRatio (S.w d) b < 1 := (maxInProof_108 (S.w d) b (hbnImpl 0)).1 hd1Impl
    unfold ToMultisetCondition at hd
    rw [ite_eq_right (by rw [hA]; exact lt_irrefl 1), hbbImpl] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have hFinrankIdentity_31 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → logLeNatAbs γ ≤ logLeNatAbs X := by
    intro γ hγ h
    have h' := withZeroNeZeroIffExistsLe_6 (pow_ne_zero 2 hγ) (pow_ne_zero 2 hClosedBallMembership) h
    rw [powEqMul_97 hγ, powEqMul_97 hClosedBallMembership] at h'
    push_cast at h'; linarith
  have hMaxEqBy_31 : max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ≤ max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) := by
    by_contra hc; exact hem ((maxInProof_108 S.finsuppStrictBound b (hbnImpl 0)).1 (not_le.1 hc))
  have hnA : maxCoordinateValuation S.finsuppStrictBound b = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) := by
    rw [maxIdentity_255, max_eq_left hMaxEqBy_31]
  have hMaxIdentity_26 : 0 < max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof (hbnImpl 0))) (le_max_left _ _)
  have hEquivPermEqMapDiv : S.finsuppStrictBound (eighthPowerDifference b) < max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ^ 8 := by
    have h := hI
    unfold eighthPowerGapRatio smallerPairValuationRatio at h
    rw [hnA, min_eq_right hMaxEqBy_31, div_pow, div_lt_div_iff_of_pos_right (pow_pos hMaxIdentity_26 8)] at h
    exact h
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have h23 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    rcases lt_trichotomy (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h | h | h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 3) ^ 8 := by
        rw [hPowEqLtOfLeOfNe, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hEquivPermEqMapDiv; exact lt_irrefl _ hEquivPermEqMapDiv
    · exact h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 2) ^ 8 := by
        rw [hPowEqLtOfLeOfNe, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hEquivPermEqMapDiv; exact lt_irrefl _ hEquivPermEqMapDiv
  have h01Impl : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := by
    have hgeImpl : max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ^ 8 ≤ max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le hMaxEqBy_31 8
    rcases lt_trichotomy (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h | h | h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at hgeImpl; exact lt_irrefl _ (lt_of_lt_of_le hEquivPermEqMapDiv hgeImpl)
    · exact h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at hgeImpl; exact lt_irrefl _ (lt_of_lt_of_le hEquivPermEqMapDiv hgeImpl)
  rw [h01Impl, max_self] at hnA hMaxEqBy_31
  rw [h23, max_self] at hMaxEqBy_31 hEquivPermEqMapDiv
  have hSymbol_15 : coordinateWronskian D b 3 1 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 1 (by decide)
  have hSymbol_7 : coordinateWronskian D b 2 3 ≠ 0 := aevalElim_16.atTopAlgebraMap 2 3 (by decide)
  have hSymbol_26 : coordinateWronskian D b 3 2 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 2 (by decide)
  have hm : logLeNatAbs (S.finsuppStrictBound (b 3)) ≤ logLeNatAbs (S.finsuppStrictBound (b 1)) :=
    withZeroNeZeroIffExistsLe_6 (hNeInProof (hbnImpl 3)) (hNeInProof (hbnImpl 1)) hMaxEqBy_31
  have hβ : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) < 8 * logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    rw [← map_pow] at hEquivPermEqMapDiv
    have h := withZeroNeZeroIffExistsLt_15 (hNeInProof hbe) (hNeInProof (pow_ne_zero 8 (hbnImpl 3)))
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hEquivPermEqMapDiv
    rw [powEqMul_100 _ (hbnImpl 3)] at h
    push_cast at h; exact h
  have finsuppSingle_53 : ∀ n : ℕ, n ≠ 0 → logLeNatAbs (S.finsuppStrictBound (2 ^ n)) < 0 := by
    intro n hn
    have h : S.finsuppStrictBound (2 ^ n) < S.finsuppStrictBound 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := withZeroNeZeroIffExistsLt_15 (hNeInProof (pow_ne_zero n htwo)) (hNeInProof one_ne_zero)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
    rwa [map_one, valueEqZero_1187] at h'
  have logLeMul : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by have := finsuppSingle_53 2 (by norm_num); norm_num at this; exact this
  have argumentInProof_5 : logLeNatAbs (S.finsuppStrictBound 8) < 0 := by have := finsuppSingle_53 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := hfull.1
  have hN : S.finsuppStrictBound (b 1) ≠ 0 := hNeInProof (hbnImpl 1)
  have hM : S.finsuppStrictBound (b 3) ≠ 0 := hNeInProof (hbnImpl 3)
  have hCardBound_12 : maxCoordinateValuation S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (b 1) ∧
      firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (b 3) / S.finsuppStrictBound (b 1) ∧
      eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (eighthPowerDifference b) / S.finsuppStrictBound (b 1) ^ 8 ∧
      S.finsuppStrictBound (coordinateWronskian D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) q.1 q.2)) ∧
      S.finsuppStrictBound (coordinateWronskian D b 2 3) ≤ max (S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) 0 1)) (S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) 2 3)) := by
    cases s
    · rw [show resultantIffRoots false b = b from rfl] at hs ⊢
      have hMN : S.finsuppStrictBound (b 3) = S.finsuppStrictBound (b 1) := by
        unfold ToMultisetCondition at hs
        rw [ite_eq_right hem] at hs
        have h := hs.1
        unfold firstPairValuationRatio at h
        rw [maxIdentity_255] at h
        change max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) / max (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)))
          (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = 1 at h
        rw [h23, h01Impl, max_self, max_self, max_eq_right hMaxEqBy_31] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold firstPairValuationRatio; rw [hnA, h01Impl, max_self, hMN]
      · unfold eighthPowerGapRatio; rw [hnA]
    · rw [show resultantIffRoots true b = existsFrameFlat b from rfl] at hs ⊢
      have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat b) = S.finsuppStrictBound (b 1) := by
        rw [maxIdentity_255]
        change max (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = _
        rw [h23, h01Impl, max_self, max_self, max_eq_right hMaxEqBy_31]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold firstPairValuationRatio; rw [hA]
        change max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) / _ = _
        rw [h23, max_self]
      · unfold eighthPowerGapRatio; rw [hA, equivPermIdentity_24 b heq]
  obtain ⟨hCNotMemAdjoin, hSymbol_69, hSymbol_65, hSymbol_76, hSumEqFinsumNonneg⟩ := hCardBound_12
  set c := resultantIffRoots s b
  set univSup_27 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  set nonUnitalSubalgebra := max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3))
  have hLtOfLtOfLeDistinct_4 : univSup_27 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof hSymbol_15)) hSymbol_76)
  have hNN : nonUnitalSubalgebra ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof hSymbol_7)) hSumEqFinsumNonneg)
  have hep : maxWronskianRatio D S.finsuppStrictBound c = univSup_27 / S.finsuppStrictBound (b 1) ^ 2 := by unfold maxWronskianRatio; rw [hCNotMemAdjoin]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c = nonUnitalSubalgebra / S.finsuppStrictBound (b 1) ^ 2 := by unfold pairedWronskianRatio; rw [hCNotMemAdjoin]
  have hSymbol_48 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) ≤ logLeNatAbs univSup_27 := withZeroNeZeroIffExistsLe_6 (hNeInProof hSymbol_15) hLtOfLtOfLeDistinct_4 hSymbol_76
  have hSymbol_34 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) ≤ logLeNatAbs nonUnitalSubalgebra := withZeroNeZeroIffExistsLe_6 (hNeInProof hSymbol_7) hNN hSumEqFinsumNonneg
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hep]; exact div_ne_zero hLtOfLtOfLeDistinct_4 (pow_ne_zero _ hN)
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by rw [hSymbol_65]; exact div_ne_zero (hNeInProof hbe) (pow_ne_zero _ hN)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by rw [hSymbol_69]; exact div_ne_zero hM hN
  have powBoundInProof_305 : logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) = logLeNatAbs univSup_27 - 2 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hep, subIdentity_263 hLtOfLtOfLeDistinct_4 (pow_ne_zero _ hN), powEqMul_97 hN]; push_cast; ring
  have hLint_4 : logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound c) = logLeNatAbs nonUnitalSubalgebra - 2 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hnn, subIdentity_263 hNN (pow_ne_zero _ hN), powEqMul_97 hN]; push_cast; ring
  have hFinrankEqBBound : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound c) = logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) - 8 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hSymbol_65, subIdentity_263 (hNeInProof hbe) (pow_ne_zero _ hN), powEqMul_97 hN]
    push_cast; ring
  have lem : logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound c) = logLeNatAbs (S.finsuppStrictBound (b 3)) - logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hSymbol_69, subIdentity_263 hM hN]
  have hMaxEqDivNonneg : max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hNbNonneg) (le_max_left _ _))
  have hMaxStrictBound : logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8)) <
      8 * (logLeNatAbs (S.finsuppStrictBound (b 3)) - logLeNatAbs (S.finsuppStrictBound (b 1))) := by
    rcases max_choice (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) with h | h <;> rw [h]
    · rw [hFinrankEqBBound]; linarith
    · have h4 : S.finsuppStrictBound 4 ≠ 0 := hNeInProof (by norm_num)
      rw [mulEqAdd_146 h4 (pow_ne_zero _ hEmNeZero), powEqMul_97 hEmNeZero, lem]
      push_cast; linarith
  have hpos : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 := by
    rw [← hz2]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have hNonnegativeEqSqLe : (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg)
  have hp2 : firstPairValuationRatio S.finsuppStrictBound c ^ 4 * max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hEmNeZero) hMaxEqDivNonneg
  have hLogEqLogPos_2 : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound c) ≤ 2 * logLeNatAbs X := by
    have hp0 : weightedWronskianRatio D S.finsuppStrictBound c ≠ 0 := by unfold weightedWronskianRatio; exact div_ne_zero hp1 hp2
    have h := withZeroNeZeroIffExistsLe_6 hp0 (pow_ne_zero 2 hClosedBallMembership) hpos
    rw [powEqMul_97 hClosedBallMembership] at h; push_cast at h; exact h
  have hAddIdentity_252 : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound c) = 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) + 2 * logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound c) -
      (4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound c) + logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8))) := by
    unfold weightedWronskianRatio
    rw [subIdentity_263 hp1 hp2,
      mulEqAdd_146 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg),
      mulEqAdd_146 (pow_ne_zero _ hEmNeZero) hMaxEqDivNonneg, powEqMul_97 hValueNeZero_27,
      powEqMul_97 hNbNonneg, powEqMul_97 hEmNeZero]
    push_cast; ring
  have hNonnegativeEqBy_5 : logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound c) + logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) ≤ logLeNatAbs X := by
    have h := hFinrankIdentity_31 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27) hNonnegativeEqSqLe
    rwa [mulEqAdd_146 hNonnegativeNeDivNeZero hValueNeZero_27] at h
  have hEquivPermIdentity_3 : eighthPowerDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      eighthPowerDifference b * coordinateWronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have b1Impl := hbnImpl 1
    have b3Impl := hbnImpl 3
    rw [Derivation.leibniz_div]
    unfold lam coordinateWronskian
    simp only [smul_eq_mul]
    field_simp
  have hEquivPermIdentity_5 : eighthPowerDifference b * lam D b * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * coordinateWronskian D b 3 1 * b 2 ^ 7 * coordinateWronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have b1Impl := hbnImpl 1
    have b2Impl := hbnImpl 2
    have b3Impl := hbnImpl 3
    have hSubEqMvPolynomial : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := hPowEqLtOfLeOfNe ▸ hbe
    rw [hPowEqLtOfLeOfNe, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam coordinateWronskian
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hEquivPermIdentity_7 : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b * coordinateWronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) +
      2 * logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) - (6 * logLeNatAbs (S.finsuppStrictBound (b 1)) + 6 * logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [subIdentity_304 _ (mul_ne_zero hbe (pow_ne_zero _ hSymbol_15))
        (mul_ne_zero (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3))),
      mulEqAdd_77 _ hbe (pow_ne_zero _ hSymbol_15),
      mulEqAdd_77 _ (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3)),
      powEqMul_100 _ hSymbol_15, powEqMul_100 _ (hbnImpl 1), powEqMul_100 _ (hbnImpl 3)]
    push_cast; ring
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  have hPowIdentity_955 : logLeNatAbs (S.finsuppStrictBound (8 * coordinateWronskian D b 3 1 * b 2 ^ 7 * coordinateWronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      logLeNatAbs (S.finsuppStrictBound 8) + logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) + 7 * logLeNatAbs (S.finsuppStrictBound (b 2)) + logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) -
        (5 * logLeNatAbs (S.finsuppStrictBound (b 1)) + 6 * logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [subIdentity_304 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2))) hSymbol_26)
        (mul_ne_zero (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3))),
      mulEqAdd_77 _ (mul_ne_zero (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2))) hSymbol_26,
      mulEqAdd_77 _ (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2)),
      mulEqAdd_77 _ h8Impl hSymbol_15,
      mulEqAdd_77 _ (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3)),
      powEqMul_100 _ (hbnImpl 2), powEqMul_100 _ (hbnImpl 1), powEqMul_100 _ (hbnImpl 3)]
    push_cast; ring
  have hSymbol_43 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) := by
    rw [show coordinateWronskian D b 3 2 = -(coordinateWronskian D b 2 3) by unfold coordinateWronskian; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (subLeMax_18 D (S.ap d) b hbnImpl heq hbe htwo) (max_lt ?_ ?_)
  · refine xLtY_8 hClosedBallMembership ?_
    rw [S.size, hEquivPermIdentity_3, hEquivPermIdentity_7]
    rw [hAddIdentity_252, powBoundInProof_305, hFinrankEqBBound, lem] at hLogEqLogPos_2
    linarith
  · refine xLtY_8 hClosedBallMembership ?_
    rw [S.size, hEquivPermIdentity_5, hPowIdentity_955, h23, hSymbol_43]
    rw [hLint_4, powBoundInProof_305] at hNonnegativeEqBy_5
    linarith

theorem maxIdentity_71 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [maxCoordinateValuation, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem maxIdentityMatrixEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (existsFrameFlat c) = smallerPairValuationRatio w c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    rw [maxIdentity_71, maxIdentity_71]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [eighthPowerGapRatio, eighthPowerGapRatio, hA, hbe], ?_⟩
  rw [smallerPairValuationRatio, smallerPairValuationRatio, hA]
  simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem maxIdentityLeMaxOfLeLeftEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : ToMultisetCondition D w δ c) :
    smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  have hA := maxIdentity_71 w c
  have h0 : maxCoordinateValuation w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ maxCoordinateValuation w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [smallerPairValuationRatio, firstPairValuationRatio, min_eq_left hle]
  unfold ToMultisetCondition at h
  split_ifs at h with hem
  · by_contra hlt
    push Not at hlt
    have e1 : maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
      rw [maxIdentity_71, hA]
      simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [firstPairValuationRatio, hA'] at h1
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem valueNeZero_578 {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, resultantIffRoots s c j ≠ 0 := by
  intro j
  cases s
  · simpa [resultantIffRoots] using hc j
  · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, hc]

theorem algebraMapEqPow_7 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) :
    ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (equivPermLam_2 D (S.δ d) b) = X := by
  subst hb
  set b := evalEqZero_3 (algebraMap K F z) i a with hBEqMatrix
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : SubMatrixRelEqCases D b := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) (by simpa using S.small) S.subgroupEquivIdentity hz' ha
      (i, false)).1
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hFullEqBy := hfull
  obtain ⟨⟨s, hs, -, -⟩, aMemB⟩ := hfull
  have h0 : S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) = X := aMemB.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      (s' = true → S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have hscImpl := maxIdentityLeMaxOfLeLeftEq D (S.w d) (S.δ d) _ (valueNeZero_578 b aevalElim_16.ne s') hs'
      have hC' := powStrictBound_70 S b aevalElim_16.ne hI d
      have hns : eighthPowerGapRatio (S.w d) (resultantIffRoots s' b) = eighthPowerGapRatio (S.w d) b ∧
          smallerPairValuationRatio (S.w d) (resultantIffRoots s' b) = smallerPairValuationRatio (S.w d) b := by
        cases s'
        · simp [resultantIffRoots]
        · simpa [resultantIffRoots] using maxIdentityMatrixEq (S.w d) b aevalElim_16.eq
      have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s' b) < firstPairValuationRatio (S.w d) (resultantIffRoots s' b) ^ 8 := by
        rw [← hscImpl, hns.1, hns.2]; exact hC'
      unfold maxNonnegative_3
      rw [ite_eq_left hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact subLtX_2 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
        (by simpa [resultantIffRoots] using hs')
  have hle : ∀ d, S.w d (equivPermLam_2 D S.δ0 b) ≤ S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have maxNonnegative_9 : maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans maxNonnegative_9)
    have hPowEqLtTwoPowSelf : S.w d (equivPermLam_2 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [resultantIffRoots] using hX
      · have e := hF rfl
        have hX' : S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b)) ≤ X := by simpa [resultantIffRoots] using hX
        have : equivPermLam_2 D (S.δ d) b =
            equivPermLam_2 D (S.δ d) (existsFrameFlat b) - (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := subLtX_3 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
    have : equivPermLam_2 D S.δ0 b = equivPermLam_2 D (S.δ d) b - (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ hPowEqLtTwoPowSelf hE.le
  have hallImpl := valuationNeZeroIffEq_2 S (equivPermLam_2 D S.δ0 b) hle
  intro d
  have hd0Impl : S.w d (equivPermLam_2 D S.δ0 b) = X := (hallImpl d).trans h0
  have hE := subLtX_3 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
  have hb' : S.w d (equivPermLam_2 D (S.δ d) b) = X := by
    have : equivPermLam_2 D (S.δ d) b = (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) + equivPermLam_2 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hd0Impl]; exact hE)]
    exact hd0Impl
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) = X := by
    cases s'
    · simpa [resultantIffRoots] using hb'
    · have e := hF rfl
      have : equivPermLam_2 D (S.δ d) (existsFrameFlat b) =
          (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) + equivPermLam_2 D (S.δ d) b := by ring
      simp only [resultantIffRoots, ite_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem maxIdentity_203 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem maxIdentityMaxCommEq_5 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp [existsFrameFlat]
  exact max_comm _ _

theorem xIdentity_143 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem univBound_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, existsFrameFlat y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [coordinateWronskian, hy]

theorem unfoldLeAntisymmEq_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat x) = maxWronskianRatio D w x := by
  unfold maxWronskianRatio
  rw [maxIdentityMaxCommEq_5]
  congr 1
  refine le_antisymm (univBound_14 D w x) ?_
  have h := univBound_14 D w (existsFrameFlat x)
  rwa [xIdentity_143] at h

theorem nonnegativeIdentity_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat x) = pairedWronskianRatio D w x := by
  unfold pairedWronskianRatio
  rw [maxIdentityMaxCommEq_5]
  simp [coordinateWronskian, existsFrameFlat, max_comm]

theorem unfoldMinCommEq {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    smallerPairValuationRatio w (existsFrameFlat x) = smallerPairValuationRatio w x := by
  unfold smallerPairValuationRatio
  rw [maxIdentityMaxCommEq_5]
  simp [existsFrameFlat, min_comm]

theorem unfoldEquivPermEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat x) = eighthPowerGapRatio w x := by
  unfold eighthPowerGapRatio
  rw [maxIdentityMaxCommEq_5]
  congr 2
  simp only [eighthPowerDifference, existsFrameFlat]
  simp
  linear_combination -heq

theorem powLeMax_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (eighthPowerDifference a) ≤ M ^ 8) (h13 : w (coordinateWronskian D a 1 3) ≤ Q) (hB : N * w (equivPerm_8 D δ a) ≤ B) :
    w (coordinateWronskian D a 1 3) * N ^ 9 * w (coordinateWronskian D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (scaledDifferentialMinor D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have ha2Impl : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) =
      equivPerm_8 D δ a * a 2 ^ 14 - (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) := by
    unfold equivPerm_8; field_simp; ring
  have e1 : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) =
      w (coordinateWronskian D a 1 3) * N ^ 9 * w (coordinateWronskian D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (equivPerm_8 D δ a) * N ^ 14 = N * w (equivPerm_8 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (eighthPowerDifference a) * w (a 0) * w (coordinateWronskian D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem powLeMax_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (equivPerm_6 D δ a) ≤ B) :
    w (scaledDifferentialMinor D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (coordinateWronskian D a 1 3) * w (coordinateWronskian D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : scaledDifferentialMinor D δ a 0 ^ 2 = equivPerm_6 D δ a * a 0 ^ 7 - a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3 := by
    unfold equivPerm_6; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (equivPerm_6 D δ a) * N ^ 7 = N * w (equivPerm_6 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem mulEqAdd_175 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 2 3 + c 3 * coordinateWronskian D c 0 2 := by
  simp only [coordinateWronskian]; ring

theorem mulIdentity_1402 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
  simp only [coordinateWronskian]; ring

theorem powIdentity_618 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ h8Impl
  push_cast at hD
  linear_combination hD

theorem powEqEquivPerm_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
  have hD := powIdentity_618 D c h8Impl heq
  simp only [coordinateWronskian, eighthPowerDifference]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem powIdentity_436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * coordinateWronskian D c 3 2 = c 1 ^ 7 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * coordinateWronskian D c 0 2 := by
  have hD := powIdentity_618 D c h8Impl heq
  simp only [coordinateWronskian]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem maxIdentityMaxCommEq_8 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 1 x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp only [equivPermLam]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem maxIdentityMaxCommEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 3 x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp only [equivPermLam]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem powIdentity_1046 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 x) 2 ^ 2 = scaledDifferentialMinor D δ (equivPermLam 3 x) 0 ^ 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivativeEqMul_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ maxCoordinateValuation w a) (h2 : w (a 2) = maxCoordinateValuation w a) :
    derivativeInProof_2 D w δ a = maxCoordinateValuation w a * w (equivPerm_8 D δ a) := by
  simp [derivativeInProof_2, h0, h2]

theorem derivativeEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = maxCoordinateValuation w a) :
    derivativeInProof_2 D w δ a = maxCoordinateValuation w a * w (equivPerm_6 D δ a) := by
  simp [derivativeInProof_2, h0]

theorem mulLtPow_5 (N M Q q X : Γ) (hMLtN : M < N) (hMPos : 0 < M) (hXPos : 0 < X)
    (hNpos : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos hMPos hXPos) (pow_pos hNpos 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ hMLtN zero_le (by norm_num)))

theorem powStrictBound_94 (N M Q p X m : Γ) (hMLtN : M < N) (hXPos : 0 < X) (hNpos : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos (pow_pos hNpos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem powStrictBound_58 (N M Q p X t m : Γ) (hMLtN : M < N) (hXPos : 0 < X) (hNpos : 0 < N)
    (hQPos : 0 < Q) (hPPos : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hMLtN.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos hXPos (pow_pos hNpos 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
          (mul_pos (mul_pos hNpos hQPos) hPPos)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem mulLtPow_10 (N M Q p X t a m : Γ) (hMLtN : M < N) (hNpos : 0 < N)
    (hXPos : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hT2Impl : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos hXPos (pow_pos hNpos 13)) ht
  have coefficientNormMvPolynomial : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos (pow_pos hNpos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (hT2Impl.trans_le hL) (max_lt (hm hL) (coefficientNormMvPolynomial.trans_le hL))))
end submoduleInProof_516
end Arithmetic.FourTermEighthPowers
end
end
