import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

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

theorem ofLexIdentity_13 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [logLeNatAbs, dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [primrecSucc, dite_eq_right WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_13, ofLexIdentity_13, ofLexIdentity_13, toAdd_mul]
  rfl

theorem logInvEq {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, ofLexIdentity_13, ofLexIdentity_13, toAdd_inv]
  rfl

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [ofLexIdentity_13, ofLexIdentity_13] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem negLeNegIffLogLeLogLe {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (xLtY hx (not_le.mp c)))

theorem maxIdentity_21 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (negLeNegIffLogLeLogLe hx h)]
  · rw [max_eq_left h, max_eq_left (negLeNegIffLogLeLogLe hy h)]

theorem maxIff {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def AtTopCondition (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ logLeNatAbs x = logLeNatAbs y

theorem AtTopCondition.reflImpl (x : Γ) : AtTopCondition x x := ⟨Iff.rfl, rfl⟩

theorem AtTopCondition.symm {x y : Γ} (h : AtTopCondition x y) : AtTopCondition y x := ⟨h.1.symm, h.2.symm⟩

theorem AtTopCondition.trans {x y z : Γ} (h : AtTopCondition x y) (h' : AtTopCondition y z) : AtTopCondition x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem AtTopCondition.mul {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [mulBoundInProof_5 hx hy, mulBoundInProof_5 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AtTopCondition.fderivIdentity {x x' : Γ} (h : AtTopCondition x x') : AtTopCondition x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [logInvEq hx, logInvEq (mt h.1.mpr hx), h.2]

theorem AtTopCondition.evalLePow {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.fderivIdentity

theorem AtTopCondition.pow {x x' : Γ} (h : AtTopCondition x x') (n : ℕ) : AtTopCondition (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact AtTopCondition.reflImpl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem AtTopCondition.max {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [maxIff, maxIff, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [maxIdentity_21 hx hy, maxIdentity_21 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AtTopCondition.submoduleEqTop {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, AtTopCondition (f i) (g i)) :
    AtTopCondition (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact AtTopCondition.reflImpl _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem maxIdentity_194 {x y c : Γ} (h : AtTopCondition x y) : logLeNatAbs (max x c) = logLeNatAbs (max y c) := by
  have := (h.max (AtTopCondition.reflImpl c)).2
  exact this

theorem mapEqZeroSize {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : AtTopCondition (S.w d g) (S.finsuppStrictBound g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : logLeNatAbs x = logLeNatAbs y) (h2 : primrecSucc x = primrecSucc y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_13, ofLexIdentity_13] at h1
  rw [primrecSuccEqOfLex, primrecSuccEqOfLex, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem twoNeZeroSizeEq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine aEqB_16 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.hPrimrecSuccEqZero]
  have := S.const d 2
  rwa [map_ofNat] at this

end submoduleInProof_397

namespace submoduleInProof_397

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_inv]
  rfl

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (h0x : primrecSucc x = 0) (hPrimrecSuccEqZero_9 : primrecSucc y = 0) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (negLeNegIffLogLeLogLe hx h.le) with h' | h'
  · exact h'
  · exact absurd (aEqB_16 hx hy h' (h0x.trans hPrimrecSuccEqZero_9.symm)) h.ne

theorem detFinThreeLt {x y x' y' : Γ} (hx : AtTopCondition x x') (hy : AtTopCondition y y') (hy0 : y ≠ 0)
    (h : logLeNatAbs x < logLeNatAbs y) : x' < y' :=
  xLtY (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, AtTopCondition (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem detFinThree : AtTopCondition (maxCoordinateValuation w a) (maxCoordinateValuation w' a) := AtTopCondition.submoduleEqTop _ fun i _ => hw (a i)

theorem detFinThree_5 : AtTopCondition (maxWronskianRatio D w a) (maxWronskianRatio D w' a) :=
  (AtTopCondition.submoduleEqTop _ fun _ _ => hw _).evalLePow ((detFinThree hw a).pow 2)

theorem nonnegativeInProof_7 : AtTopCondition (pairedWronskianRatio D w a) (pairedWronskianRatio D w' a) :=
  ((hw _).max (hw _)).evalLePow ((detFinThree hw a).pow 2)

theorem unfoldMax : AtTopCondition (smallerPairValuationRatio w a) (smallerPairValuationRatio w' a) := by
  unfold smallerPairValuationRatio
  refine AtTopCondition.evalLePow ?_ (detFinThree hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have e1' := h1.1.mp e1
      rw [e1, e1', min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have e2' := h2.1.mp e2
      rw [e2, e2', min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have n2Impl := mt h2.1.mpr e2
    rcases lt_trichotomy (logLeNatAbs (max (w (a 0)) (w (a 1)))) (logLeNatAbs (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (xLtY e2 l).le,
        min_eq_left (detFinThreeLt h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (xLtY e1 l).le,
        min_eq_right (detFinThreeLt h2 h1 e1 l).le, h2.2]

theorem maxInProof_111 : AtTopCondition (firstPairValuationRatio w a) (firstPairValuationRatio w' a) := ((hw _).max (hw _)).evalLePow (detFinThree hw a)

theorem detFinThree_4 : AtTopCondition (eighthPowerGapRatio w a) (eighthPowerGapRatio w' a) := (hw _).evalLePow ((detFinThree hw a).pow 8)

theorem detFinThree_3 : AtTopCondition (firstWronskianRatio D w a) (firstWronskianRatio D w' a) := (hw _).evalLePow ((detFinThree hw a).pow 2)

theorem detFinThree_11 (k : Fin 4) : AtTopCondition (scaledMinorValuationRatio D w δ a k) (scaledMinorValuationRatio D w' δ a k) :=
  (hw _).evalLePow ((detFinThree hw a).pow 3)

theorem detFinThree_2 : AtTopCondition (maxScaledMinorRatio D w δ a) (maxScaledMinorRatio D w' δ a) := AtTopCondition.submoduleEqTop _ fun k _ => detFinThree_11 D hw δ a k

theorem maxInProof_109 : AtTopCondition (weightedWronskianRatio D w a) (weightedWronskianRatio D w' a) :=
  (((detFinThree_5 D hw a).pow 4).mul ((detFinThree_4 hw a).pow 2)).evalLePow
    (((maxInProof_111 hw a).pow 4).mul ((detFinThree_4 hw a).max ((hw 4).mul ((maxInProof_111 hw a).pow 8))))

end
end submoduleInProof_397

namespace submoduleInProof_397

def DisjointSubgroupEquivCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  maxNonnegative_3 D w δ b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2

theorem nonnegativeIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxNonnegativeNonnegative D w δ b = if DisjointSubgroupEquivCondition D w δ b then pairedWronskianRatio D w b * maxWronskianRatio D w b else univSup_4 D w δ b := by
  unfold maxNonnegativeNonnegative; exact if_congr Iff.rfl rfl rfl

theorem aIdentity_140 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : subMemSubmodule a ζ (0, false) = a := by
  simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]

theorem finCasesEq_18 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem iIdentity_23 (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem unfoldLeAntisymmEq_53 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [finCasesEq_18]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (existsFrameFlat b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [finCasesEq_18, iIdentity_23] at this
    exact this

theorem detFinThreeEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) i j =
      coordinateWronskian D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [coordinateWronskian, finCasesEq_18]

theorem unfoldLeAntisymmEq_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_53]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [detFinThreeEq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [detFinThreeEq, iIdentity_23] at this
    exact this

theorem nonnegativeIdentity_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_53, show coordinateWronskian D (existsFrameFlat b) 0 1 = coordinateWronskian D b 2 3 from rfl,
    show coordinateWronskian D (existsFrameFlat b) 2 3 = coordinateWronskian D b 0 1 from rfl, max_comm]

theorem nonnegativeIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s b) * maxWronskianRatio D w (resultantIffRoots s b) = pairedWronskianRatio D w b * maxWronskianRatio D w b := by
  cases s
  · rfl
  · show pairedWronskianRatio D w (existsFrameFlat b) * maxWronskianRatio D w (existsFrameFlat b) = _
    rw [nonnegativeIdentity_16, unfoldLeAntisymmEq_15]

theorem nonnegativeInProof_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    AtTopCondition (pairedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s)))
      (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, s0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, s0))) := by
  unfold subMemSubmodule
  rw [nonnegativeIdentity_12, nonnegativeIdentity_12]
  exact (nonnegativeInProof_7 D (mapEqZeroSize S d) _).mul (detFinThree_5 D (mapEqZeroSize S d) _)

theorem addIdentity_781 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k (existsFrameFlat b) = equivPermLam (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem addIdentity_756 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k b = equivPermLam (k + 2) (existsFrameFlat b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem univSupIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    univSup_4 D w δ (subMemSubmodule a ζ (i, s)) = univSup_4 D w δ (subMemSubmodule a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => derivativeInProof_2 D w δ (equivPermLam k (resultantIffRoots true (evalEqZero_3 ζ i a)))) =
      Finset.univ.sup (fun k => derivativeInProof_2 D w δ (equivPermLam k (resultantIffRoots false (evalEqZero_3 ζ i a))))
    simp only [resultantIffRoots, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [addIdentity_781]
      exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k (evalEqZero_3 ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [addIdentity_756]
      exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k (existsFrameFlat (evalEqZero_3 ζ i a))))
        (Finset.mem_univ _)

theorem oneIdentity_464 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'

theorem leSupMemUnivLe_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (subMemSubmodule a ζ q i) ≤ maxCoordinateValuation w a := by
  have hle : ∀ j, w (a j) ≤ maxCoordinateValuation w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, hle]

theorem supLeLtOfLtOfLeLt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (hNeInProof : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) :
    w (subMemSubmodule a ζ q 0) < maxCoordinateValuation w a ∧ w (subMemSubmodule a ζ q 1) < maxCoordinateValuation w a := by
  have hb : maxCoordinateValuation w (subMemSubmodule a ζ q) ≤ maxCoordinateValuation w a := Finset.sup_le fun i _ => leSupMemUnivLe_5 w a ζ hζ q i
  have hM : 0 < maxCoordinateValuation w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (subMemSubmodule a ζ q 0) ≤ maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (subMemSubmodule a ζ q 1) ≤ maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : maxCoordinateValuation w (subMemSubmodule a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < maxCoordinateValuation w (subMemSubmodule a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem powStrictBound_130 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem mvPolynomialExistsMemEqSup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < maxCoordinateValuation w a) : False := by
  obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have hMatrixIdentity_3 : w (a mvPolynomialInProof) = maxCoordinateValuation w a := hk0Impl.symm
  have hk : mvPolynomialInProof = k := by
    by_contra c; exact absurd hMatrixIdentity_3 (h mvPolynomialInProof c).ne
  subst hk
  have e := hs.eq
  have key : w (a mvPolynomialInProof ^ 8) < maxCoordinateValuation w a ^ 8 := by
    fin_cases mvPolynomialInProof <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 1 (by decide)))
        (powStrictBound_130 w (h 2 (by decide)))) (powStrictBound_130           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 0 (by decide)))
        (powStrictBound_130 w (h 3 (by decide)))) (powStrictBound_130           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 0 (by decide)))
        (powStrictBound_130 w (h 3 (by decide)))) (powStrictBound_130           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 1 (by decide)))
        (powStrictBound_130 w (h 2 (by decide)))) (powStrictBound_130           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [hMatrixIdentity_3] at key
  exact lt_irrefl _ key

theorem qIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : q = q' := by
  have hw := oneIdentity_464 w ζ hζ
  obtain ⟨h0, h1⟩ := supLeLtOfLtOfLeLt w a ζ hw hs.ne q h
  obtain ⟨h0Impl, h1Impl⟩ := supLeLtOfLtOfLeLt w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hw] at h0 h1 h0Impl h1Impl <;>
    try rfl
  all_goals first
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 0 ?_; intro j hj
       fin_cases j <;> (simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 1 ?_; intro j hj
       fin_cases j <;> (simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 2 ?_; intro j hj
       fin_cases j <;> (simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 3 ?_; intro j hj
       fin_cases j <;> (simp at hj ⊢) <;> assumption)

theorem primrecSuccEqZero_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (b i))
  show primrecSucc (Finset.univ.sup fun i => S.finsuppStrictBound (b i)) = 0
  rw [hi]
  exact S.hPrimrecSuccEqZero _

theorem primrecSuccEqZero_170 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (h0 : firstPairValuationRatio S.finsuppStrictBound b ≠ 0) : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := by
  have hN : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by
    intro e; apply h0; unfold firstPairValuationRatio; rw [e, div_zero]
  have hM : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ≠ 0 := by
    intro e; apply h0; unfold firstPairValuationRatio; rw [e, zero_div]
  have hPrimrecSuccIdentity_16 : primrecSucc (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = 0 := by
    rcases max_choice (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with e | e <;> rw [e] <;> exact S.hPrimrecSuccEqZero _
  unfold firstPairValuationRatio
  rw [div_eq_mul_inv, primrecSuccIdentity hM (inv_ne_zero hN), primrecSuccIdentity_4 hN, hPrimrecSuccIdentity_16, primrecSuccEqZero_34 S b]
  simp

theorem oneStrictBound_86 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : firstPairValuationRatio S.finsuppStrictBound b < 1) : firstPairValuationRatio (S.w d) b < 1 := by
  have hs : AtTopCondition (firstPairValuationRatio (S.w d) b) (firstPairValuationRatio S.finsuppStrictBound b) := maxInProof_111 (fun g => mapEqZeroSize S d g) b
  by_cases h0 : firstPairValuationRatio S.finsuppStrictBound b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : primrecSucc (1 : Γ) = 0 := by simpa using S.hPrimrecSuccEqZero 1
  have hl := withZeroNeZeroIffExistsLt h0 (primrecSuccEqZero_170 S b h0) h1 h
  exact detFinThreeLt hs.symm (AtTopCondition.reflImpl 1) one_ne_zero hl

theorem addIdentity_1282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedCoordinateMinor D a y k + deletedCoordinateMinor D a e k := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem succAboveIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem univBound_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (deletedCoordinateMinor D a e k) ≤
      c * maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  rw [succAboveIdentity_4]
  have hM : ∀ i s t, w (e i * coordinateWronskian D a s t) ≤
      c * maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem subLePow_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) ≤ S.finsuppStrictBound 8 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.finsuppStrictBound (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k =
      4 * deletedCoordinateMinor D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold scaledDifferentialMinor; rw [hcol, addIdentity_1282]; ring
  have hbdImpl := univBound_13 D S.finsuppStrictBound b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.finsuppStrictBound 2) k hφ'
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, h8Impl, mul_assoc]
  refine mul_le_mul_right (hbdImpl.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : maxCoordinateValuation S.finsuppStrictBound b = 0
  · simp [h0]
  · apply le_of_eq
    unfold maxWronskianRatio
    rw [show maxCoordinateValuation S.finsuppStrictBound b ^ 3 = maxCoordinateValuation S.finsuppStrictBound b ^ 2 * maxCoordinateValuation S.finsuppStrictBound b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem maxIdentity_237 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, logLeNatAbs (max (f i) c) = logLeNatAbs (max (g i) c)) :
    logLeNatAbs (max (s.sup f) c) = logLeNatAbs (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (maxIff.mp m).2
    rw [e, e, maxIdentity_21 (n _) (n _), maxIdentity_21 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem maxIdentity_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam k b)) c) = logLeNatAbs (max (derivativeInProof_2 D w' δ' (equivPermLam k b)) c)) :
    logLeNatAbs (max (univSup_4 D w δ b) c) = logLeNatAbs (max (univSup_4 D w' δ' b) c) :=
  maxIdentity_237 _ _ _ hc fun k _ => h k

theorem primrecSuccEqZero_46 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) : primrecSucc (maxCoordinateValuation S.finsuppStrictBound c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.finsuppStrictBound (c i)
  unfold maxCoordinateValuation; rw [e]; exact S.hPrimrecSuccEqZero _

theorem mapZeroMapNeZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = maxCoordinateValuation (S.w d) c) : S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
  have hs := detFinThree (mapEqZeroSize S d) c
  by_cases h0 : c i = 0
  · have e : maxCoordinateValuation (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.finsuppStrictBound (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have hDetFinThree_24 : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ i)) zero_le)
  refine aEqB_16 n0 hDetFinThree_24 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.hPrimrecSuccEqZero, primrecSuccEqZero_46]

theorem maxIdentity_245 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have hvImpl : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at hvImpl
      exact (mul_le_mul_right hvImpl r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at hvImpl
      exact (mul_le_mul_right hvImpl r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem maxIdentity_105 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem maxIdentity_256 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (dualNumberDir toOverBaseChange : F)
    (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir)),
    maxIdentity_245 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]

theorem maxIdentity_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c)
    (t2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c)
    (hA : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0)
    (hB : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0)
    (hB' : S.finsuppStrictBound (c 0) ≠ maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) ≠ maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) c) x0) = logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 c) x0) := by
  unfold derivativeInProof_2
  by_cases e0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [ite_eq_left e0, ite_eq_left (t0.mpr e0)]; exact maxIdentity_256 S d c x0 _ _ (hA e0)
  rw [ite_eq_right e0, ite_eq_right (mt t0.mp e0)]
  by_cases e2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [ite_eq_left e2, ite_eq_left (t2.mpr e2)]; exact maxIdentity_256 S d c x0 _ _ (hB e2)
  rw [ite_eq_right e2, ite_eq_right (mt t2.mp e2)]
  exact maxIdentity_256 S d c x0 _ _ (hB' e0 e2)

theorem maxIdentity_187 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem powEqAdd_23 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem addLeMax_50 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← maxIdentity_187, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem equivPermLeMax_15 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold equivPerm_6; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [mul_assoc]; exact subLePow_10 S d c 0
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0)) / maxCoordinateValuation S.finsuppStrictBound c ^ 7)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c *
          max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) / maxCoordinateValuation S.finsuppStrictBound c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have e7Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), e7Impl]
        ac_rfl

theorem equivPermLeMax_14 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c = c 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold equivPerm_8; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [mul_assoc]; exact subLePow_10 S d c 2
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  have h0 : S.finsuppStrictBound (c 0) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c *
          max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) *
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

theorem univEqMax_2 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem finCasesAcRflEq_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_2] <;> ac_rfl


theorem jDistinct_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordinateValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordinateValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordinateValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordinateValuation w a ^ 8 → w y < maxCoordinateValuation w a ^ 8 → w t < maxCoordinateValuation w a ^ 8 →
      w (x + y - t) < maxCoordinateValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hKEqFinCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hKEqFinCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem existsMemEqSupUnivEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (existsDenCast : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordinateValuation w a) :
    w (a k) = maxCoordinateValuation w a ∧ w (a l) = maxCoordinateValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordinateValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := jDistinct_2 w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordinateValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem ltOfLtOfLeZeroLtIffLt_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have h0 : 0 < maxCoordinateValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairValuationRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem iffClsValuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairValuationRatio S.finsuppStrictBound c < 1)
    (j : Fin 4) : S.w d (c j) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c j) = maxCoordinateValuation S.finsuppStrictBound c := by
  have cls : ∀ v : Valuation F Γ, firstPairValuationRatio v c < 1 →
      v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
    intro v hvImpl
    obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 v c hb hvImpl
    obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact analyticAtInProof
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨analyticAtInProof, l1, e2, e3Impl⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (oneStrictBound_86 S d c h)
  obtain ⟨b0Impl, b1Impl, b2Impl, b3Impl⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e b0Impl.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e b1Impl.ne⟩
  · exact ⟨fun _ => b2Impl, fun _ => a2⟩
  · exact ⟨fun _ => b3Impl, fun _ => a3⟩

theorem iffKeyFinCases {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairValuationRatio S.finsuppStrictBound c < 1)
    (k i : Fin 4) :
    S.w d (equivPermLam k c i) = maxCoordinateValuation (S.w d) (equivPermLam k c) ↔ S.finsuppStrictBound (equivPermLam k c i) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
  rw [finCasesAcRflEq_2, finCasesAcRflEq_2]
  have key := iffClsValuation S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem addIdentity_780 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedCoordinateMinor D a y k + deletedCoordinateMinor D a e k := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem succAboveIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem subLeMax_17 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) ≤ S.finsuppStrictBound 8 * max (max
      (S.finsuppStrictBound (b (k.succAbove 2)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 0) (k.succAbove 1)))
      (S.finsuppStrictBound (b (k.succAbove 1)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 0) (k.succAbove 2))))
      (S.finsuppStrictBound (b (k.succAbove 0)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.finsuppStrictBound (e i) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k = 4 * deletedCoordinateMinor D b e k := by
    unfold scaledDifferentialMinor; rw [hcol, addIdentity_780]; ring
  have term : ∀ i s t, S.finsuppStrictBound (e i * coordinateWronskian D b s t) ≤
      S.finsuppStrictBound 2 * (S.finsuppStrictBound (b i) * S.finsuppStrictBound (coordinateWronskian D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, succAboveIdentity_8]
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  rw [h8Impl, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace MaxMaxMaxCommPosbTheory

theorem maxIdentity_140 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (dualNumberDir toOverBaseChange : F) (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0 ∨ S.finsuppStrictBound (dualNumberDir - toOverBaseChange) < S.finsuppStrictBound toOverBaseChange) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir))]
  rcases h with h | h
  · rw [maxIdentity_245 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]
  · rw [maxIdentity_105 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]

theorem maxIdentity_246 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) < S.finsuppStrictBound (equivPerm_6 D S.δ0 c))
    (hB : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) < S.finsuppStrictBound (equivPerm_8 D S.δ0 c))
    (hB' : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.finsuppStrictBound (equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (detFinThree_19 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D S.δ0 c - equivPerm_8 D S.δ0 c) ≤ x0)
    (detFinThree_25 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D S.δ0 c - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (detFinThree_27 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D S.δ0 c - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) c) x0) = logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 c) x0) := by
  have aMemIntermediateField_2 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ maxCoordinateValuation v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold derivativeInProof_2
  by_cases d0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c
  · have a0 := mapZeroMapNeZeroEq S d c 0 d0
    rw [ite_eq_left d0, ite_eq_left a0]
    exact maxIdentity_140 S d c x0 _ _ (hA a0)
  rw [ite_eq_right d0]
  by_cases d2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c
  · have a2 := mapZeroMapNeZeroEq S d c 2 d2
    rw [ite_eq_left d2, maxIdentity_140 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
    · rw [ite_eq_left a0, maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_19 a0 a2)]
    · rw [ite_eq_right a0, ite_eq_left a2]
  rw [ite_eq_right d2]
  obtain ⟨d1, d3⟩ := existsMemEqSupUnivEq (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (aMemIntermediateField_2 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (aMemIntermediateField_2 _ 2) d2
    · exact absurd rfl h3
  have a1 := mapZeroMapNeZeroEq S d c 1 d1
  have a3 := mapZeroMapNeZeroEq S d c 3 d3
  rw [maxIdentity_140 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [ite_eq_left a0, maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_25 a0 a1 a3)]
  rw [ite_eq_right a0]
  by_cases a2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [ite_eq_left a2,
      maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_27 (lt_of_le_of_ne (aMemIntermediateField_2 _ 0) a0) a1 a2 a3)]
  rw [ite_eq_right a2]

theorem univIdentity_108 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem univIdentityUnfoldEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (c ∘ σ) = maxWronskianRatio D w c := by
  have h1 : maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c :=
    univIdentity_108 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold maxWronskianRatio
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact univIdentity_108 _ hs (fun q => w (coordinateWronskian D c q.1 q.2))

theorem unfoldUnivIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (scaledDifferentialMinor D δ (c ∘ σ) k) = w (scaledDifferentialMinor D δ c (σ k))) :
    maxScaledMinorRatio D w δ (c ∘ σ) = maxScaledMinorRatio D w δ c := by
  unfold maxScaledMinorRatio
  have h1 := (univIdentityUnfoldEq_2 D w c σ hσ).1
  have : scaledMinorValuationRatio D w δ (c ∘ σ) = fun k => scaledMinorValuationRatio D w δ c (σ k) := by
    funext k
    simp only [scaledMinorValuationRatio, h1, hm]
  rw [this]
  exact univIdentity_108 σ hσ (scaledMinorValuationRatio D w δ c)

theorem valuationMapNegEq_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem mulSelfEqMulSelfIffFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (scaledDifferentialMinor D δ (c ∘ σ) k) = w (scaledDifferentialMinor D δ c (σ k)) := by
  apply valuationMapNegEq_4
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem matrixDetFinThreeEq_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ ![c 0, c 2, c 1, c 3] 0 = -scaledDifferentialMinor D δ c 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem equivPermIdentity_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c ∧ maxWronskianRatio D w ![c 0, c 2, c 1, c 3] = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ ![c 0, c 2, c 1, c 3] = maxScaledMinorRatio D w δ c ∧ equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, equivPermLam k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      equivPermLam k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have hallImpl : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (c ∘ σ) = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ (c ∘ σ) = maxScaledMinorRatio D w δ c :=
    fun σ hσ => ⟨(univIdentityUnfoldEq_2 D w c σ (hsurj σ hσ)).1,
      (univIdentityUnfoldEq_2 D w c σ (hsurj σ hσ)).2,
      unfoldUnivIdentityEq D w δ c σ (hsurj σ hσ) (mulSelfEqMulSelfIffFinCasesEq D w δ c σ hσ)⟩
  have hMulMemAdjoin : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := hallImpl ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← hMulMemAdjoin] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact hallImpl σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold equivPerm_6
    rw [matrixDetFinThreeEq_15]
    simp only [coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem maxLeX0 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ x0) :
    S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c :=
    Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem equivPermBound_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ x0) :
    (S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0) ∧
    (S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0) ∧
    (S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (equivPermLeMax_15 S d c h0).trans (maxLeX0 S c 0 x0 h),
    fun h2 => (equivPermLeMax_14 S d c h2).trans (maxLeX0 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c
  have h2' : S.finsuppStrictBound (![c 0, c 2, c 1, c 3] 2) = maxCoordinateValuation S.finsuppStrictBound ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := equivPermLeMax_14 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem powIdentity_478 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 e3Impl : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {invPosCastPosLt addIdentity_62 nonnegativeIdentity_3 hNonnegativeEqKey hNonnegativeEqLeMaxRight m0 prodEqMul H y K G : F}
    (hPowBound_94 : invPosCastPosLt = a0 * d1 - a1 * d0) (hAddIdentityBound : addIdentity_62 = a0 * d3 - a3 * d0)
    (coprimeInProof_18 : nonnegativeIdentity_3 = a1 * d2 - a2 * d1) (hPowBound_90 : hNonnegativeEqKey = a1 * d3 - a3 * d1)
    (hPowBound_93 : hNonnegativeEqLeMaxRight = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (e3Impl * nonnegativeIdentity_3 - e2 * hNonnegativeEqKey + e1 * hNonnegativeEqLeMaxRight))
    (hm2Impl : prodEqMul = 4 * (e3Impl * invPosCastPosLt - e1 * addIdentity_62 + e0 * hNonnegativeEqKey))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * e3Impl - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * prodEqMul ^ 2 + hNonnegativeEqKey * (a2 ^ 8 * a3 * invPosCastPosLt + (a0 ^ 8 - a1 ^ 8) * a0 * hNonnegativeEqKey)) =
      2 * (a2 ^ 7 * m0 * (H - y) * hNonnegativeEqKey + H * y * hNonnegativeEqKey ^ 2 - (K + G) * hNonnegativeEqKey ^ 2) -
        H ^ 2 * hNonnegativeEqKey ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * prodEqMul = (H - y) * hNonnegativeEqKey := by
    subst hPowBound_94 hAddIdentityBound coprimeInProof_18 hPowBound_90 hPowBound_93 hm0 hm2Impl hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * e3Impl - 4 * d3 * e1) * h0 +
      (-4 * a1 * e3Impl + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * hNonnegativeEqLeMaxRight - a0 ^ 7 * a2 ^ 8 * a3 * invPosCastPosLt -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * hNonnegativeEqKey = -K * hNonnegativeEqKey := by
    subst hPowBound_94 hPowBound_90 hPowBound_93 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have addBound : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * prodEqMul - (H - y) * hNonnegativeEqKey) * r1 + hNonnegativeEqKey * r2 +
    (-hNonnegativeEqKey ^ 2) * addBound

theorem equivPermLeMax_12 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (h0 : w (c 0) = maxCoordinateValuation w c) (h2' : w (c 2) = maxCoordinateValuation w c) :
    maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c) ≤ w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hNpos : (0 : Γ) < maxCoordinateValuation w c := zero_lt_iff.mpr inlInr
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have e : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
      unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (scaledDifferentialMinor D δ c k) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    intro k
    have h1 : scaledMinorValuationRatio D w δ c k ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)
    have e : w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : scaledDifferentialMinor D δ c 0 = 4 * (δ (c 3) * coordinateWronskian D c 1 2 - δ (c 2) * coordinateWronskian D c 1 3 +
      δ (c 1) * coordinateWronskian D c 2 3) := by
    unfold scaledDifferentialMinor; rw [succAboveIdentity_8]; rfl
  have hm2Impl : scaledDifferentialMinor D δ c 2 = 4 * (δ (c 3) * coordinateWronskian D c 0 1 - δ (c 1) * coordinateWronskian D c 0 3 +
      δ (c 0) * coordinateWronskian D c 1 3) := by
    unfold scaledDifferentialMinor; rw [succAboveIdentity_8]; rfl
  obtain ⟨H, differentiableOnBall_4⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, distInProof_13⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', hIntermediateFieldNonneg⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := powIdentity_478 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (invPosCastPosLt := coordinateWronskian D c 0 1)
    (addIdentity_62 := coordinateWronskian D c 0 3) (nonnegativeIdentity_3 := coordinateWronskian D c 1 2) (hNonnegativeEqKey := coordinateWronskian D c 1 3) (hNonnegativeEqLeMaxRight := coordinateWronskian D c 2 3)
    rfl rfl rfl rfl rfl hm0 hm2Impl differentiableOnBall_4 distInProof_13 hIntermediateFieldNonneg differentiableAtInProof_33
  have boundedDegree_138 : w H ≤ w 2 * maxCoordinateValuation w c ^ 8 := by rw [differentiableOnBall_4]; exact (hR K F w δ h2 hap).1 c heq
  have b4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have aclInProof : ∀ i, w (c i ^ 8) ≤ maxCoordinateValuation w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have e8 : maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 := by rw [← pow_add]
  have hPowEqPowAdd_2 : maxCoordinateValuation w c ^ 16 = maxCoordinateValuation w c ^ 8 * maxCoordinateValuation w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (b4Impl 0) (b4Impl 3)) (b4Impl 1)) (b4Impl 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := w.map_sub_le (b4Impl 0) (b4Impl 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := w.map_sub_le (b4Impl 0) (b4Impl 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ maxCoordinateValuation w c ^ 8 := by
    rw [map_mul, e8]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ maxCoordinateValuation w c ^ 8 := by
    rw [distInProof_13]
    refine w.map_add_le hPQ ?_
    rw [map_mul, e8]; exact mul_le_mul' hS (b4Impl 3)
  have aevalPderiv_5 : w K' ≤ maxCoordinateValuation w c ^ 16 := by
    rw [hIntermediateFieldNonneg, map_mul, hPowEqPowAdd_2]
    exact mul_le_mul' (w.map_sub_le (aclInProof 0) (aclInProof 1)) (w.map_sub_le (aclInProof 0) (aclInProof 2))
  have hBaseMembership : w G ≤ maxCoordinateValuation w c ^ 16 := by
    rw [differentiableAtInProof_33]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hPowEqPowAdd_2]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, e8]; exact mul_le_mul' hS (b4Impl 3)
      · rw [map_mul, e8]; exact mul_le_mul' (b4Impl 0) (w.map_add_le (b4Impl 1) (b4Impl 2))
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' (aclInProof 3) hyb
  have realInProof_55 : w H ≤ maxCoordinateValuation w c ^ 8 := boundedDegree_138.trans (mul_le_of_le_one_left' h21)
  have polynomialEval_20 : w (H - y) ≤ maxCoordinateValuation w c ^ 8 := w.map_sub_le realInProof_55 hyb
  have hKG : w (K' + G) ≤ maxCoordinateValuation w c ^ 16 := w.map_add_le aevalPderiv_5 hBaseMembership
  have hU : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0) ≤
      maxCoordinateValuation w c ^ 7 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (coordinateWronskian D c 1 3 ^ 2) ≤ (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 + H * y * coordinateWronskian D c 1 3 ^ 2 -
      (K' + G) * coordinateWronskian D c 1 3 ^ 2) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU polynomialEval_20) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' realInProof_55 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 + H * y * coordinateWronskian D c 1 3 ^ 2 -
      (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2) ≤
      w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (coordinateWronskian D c 1 3 ^ 2)
          ≤ (w 2 * maxCoordinateValuation w c ^ 8) ^ 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' boundedDegree_138 2) hp2
        _ = w 2 * (w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : equivPerm_6 D δ c - equivPerm_8 D δ c = (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 +
      H * y * coordinateWronskian D c 1 3 ^ 2 - (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold equivPerm_6 equivPerm_8 eighthPowerDifference
    rw [div_sub_div _ _ (pow_ne_zero 7 (hNeInProof 0)) (pow_ne_zero 14 (hNeInProof 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos hNpos 7) (pow_pos hNpos 14))]
  calc maxCoordinateValuation w c * w (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 +
        H * y * coordinateWronskian D c 1 3 ^ 2 - (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2)
      ≤ maxCoordinateValuation w c * (w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * (maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powEqAddIdentity_2 {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 m1 prodEqMul H invPosCastPosLt hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight : F)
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

theorem mulBoundInProof_307 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem powBoundInProof_1021 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem equivPermLeMax_5 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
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
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1021 w (hci i) 4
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
    exact powEqAddIdentity_2 (c 0) (c 1) (c 2) (c 3) (scaledDifferentialMinor D δ c 1) (scaledDifferentialMinor D δ c 2) H (coordinateWronskian D c 0 1)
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
    w.map_add_le ((mulBoundInProof_307 w hP hQ).trans_eq (by rw [← pow_add]))
      ((mulBoundInProof_307 w hG (hc4Impl 3)).trans_eq (by rw [← pow_add]))
  generalize differentiableOnBall_3 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := arithmeticAllDegreesForm
  have boundedDegree_138 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hEquivEqBy)) hYbEqLam
  have hZImpl : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w (mulBoundInProof_307 w hP hQ) hG) (hc4Impl 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (mulBoundInProof_307 w hYbEqLam (powBoundInProof_1021 w (hc4Impl 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w hP hQ)
        (w.map_add_le (mulBoundInProof_307 w (hc4Impl 1) hQ) (mulBoundInProof_307 w (hc4Impl 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a4Impl : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w (mulBoundInProof_307 w
        (mulBoundInProof_307 w hEquivEqBy hP) hQ) (hc4Impl 1)) (hc4Impl 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a4Impl
  have hPowEqBy_788 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := powBoundInProof_1021 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            mulBoundInProof_307 w (mulBoundInProof_307 w le_rfl hr) hYbEqLam
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · exact mulBoundInProof_307 w le_rfl hZImpl
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (mulBoundInProof_307 w (mulBoundInProof_307 w hPowEqBy_788 (hplImpl 0 3))
        (w.map_sub_le (mulBoundInProof_307 w (powBoundInProof_1021 w (hci 2) 7) (hplImpl 2 3))
          (mulBoundInProof_307 w (powBoundInProof_1021 w (hci 1) 7) (hplImpl 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (mulBoundInProof_307 w (mulBoundInProof_307 w le_rfl boundedDegree_138)
        (w.map_sub_le
          (mulBoundInProof_307 w (mulBoundInProof_307 w (hmi 2) (hplImpl 1 3))
            (powBoundInProof_1021 w (hci 1) 14))
          (mulBoundInProof_307 w (mulBoundInProof_307 w (hmi 1) (hplImpl 2 3))
            (powBoundInProof_1021 w (hci 2) 14)))).trans_eq ?_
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

theorem submoduleIdentity_240 {F : Type} [Field F] [CharZero F] (a b s ρ p submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (hab : a + b = s * p) (hs : s = ρ - (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 / 2)
    (h1 : submoduleInProof_24 ^ 2 + InlIdentityReprCondition ^ 2 = uniformPointsIffValuationSubring ^ 2 + IsOpenConvexCondition ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (submoduleInProof_24 ^ 2 - uniformPointsIffValuationSubring ^ 2) * (IsOpenConvexCondition ^ 2 - submoduleInProof_24 ^ 2)) =
      2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
        p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
        p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
          ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
          (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
          2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * submoduleInProof_24 ^ 2 - 4 * p * submoduleInProof_24 * uniformPointsIffValuationSubring - 4 * p * submoduleInProof_24 * IsOpenConvexCondition +
      4 * p * submoduleInProof_24 * InlIdentityReprCondition + p * uniformPointsIffValuationSubring ^ 2 + 4 * p * uniformPointsIffValuationSubring * IsOpenConvexCondition - 4 * p * uniformPointsIffValuationSubring * InlIdentityReprCondition + p * IsOpenConvexCondition ^ 2 -
      4 * p * IsOpenConvexCondition * InlIdentityReprCondition + 7 * p * InlIdentityReprCondition ^ 2) / 4) * h1

theorem powIdentity_745 {F : Type} [Field F] [CharZero F]
    (x0 x1 x2Impl powBoundInProof_2 d0 d1 d2 d3 g0Impl g1 g2 continuousLinearMapInProof m0 prodEqMul ρ : F)
    (h1 : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (h2 : x0 ^ 7 * d0 + powBoundInProof_2 ^ 7 * d3 = x1 ^ 7 * d1 + x2Impl ^ 7 * d2)
    (hm0 : m0 = 4 * (continuousLinearMapInProof * (x1 * d2 - x2Impl * d1) - g2 * (x1 * d3 - powBoundInProof_2 * d1) +
      g1 * (x2Impl * d3 - powBoundInProof_2 * d2)))
    (hm2Impl : prodEqMul = 4 * (continuousLinearMapInProof * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - powBoundInProof_2 * d0) +
      g0Impl * (x1 * d3 - powBoundInProof_2 * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) +
      (x0 ^ 4 + powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4) ^ 2 / 2) :
    x2Impl ^ 14 * (m0 ^ 2 + x1 * x2Impl * (x1 * d3 - powBoundInProof_2 * d1) * (x2Impl * d3 - powBoundInProof_2 * d2)) -
      x0 ^ 7 * (x0 ^ 7 * prodEqMul ^ 2 + (x1 * d3 - powBoundInProof_2 * d1) * (x2Impl ^ 8 * powBoundInProof_2 * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - powBoundInProof_2 * d1))) =
      2 * ((x2Impl ^ 7 * m0) * (x1 * d3 - powBoundInProof_2 * d1) * ρ - (x2Impl ^ 7 * m0) * (x1 * d3 -
          powBoundInProof_2 * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) + (powBoundInProof_2 ^ 4) -
          (x1 ^ 4) - (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) +
        (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) +
            (powBoundInProof_2 ^ 4) - (x1 ^ 4) - (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) -
        (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (x2Impl ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * ((x0 ^ 4) + (powBoundInProof_2 ^ 4) - (x1 ^ 4) -
            (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) + (powBoundInProof_2 ^ 4) - (x1 ^ 4) -
              (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) * (powBoundInProof_2 ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (x2Impl ^ 4) +
              ((x0 ^ 4) - (x2Impl ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * (x1 ^ 4) * (x2Impl ^ 4))) -
      (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * ρ ^ 2 := by
  have hab : x2Impl ^ 7 * m0 + x0 ^ 7 * prodEqMul =
      4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) * (x1 * d3 - powBoundInProof_2 * d1) := by
    subst hm0 hm2Impl
    linear_combination 4 * (g1 * powBoundInProof_2 - continuousLinearMapInProof * x1) * h2 + 4 * (d1 * continuousLinearMapInProof - d3 * g1) * h1
  have hq : x1 * x2Impl ^ 15 * (x2Impl * d3 - powBoundInProof_2 * d2) - x0 ^ 7 * x2Impl ^ 8 * powBoundInProof_2 * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - powBoundInProof_2 * d1) =
      (x1 * d3 - powBoundInProof_2 * d1) * (x0 ^ 8 - x1 ^ 8) * (x2Impl ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * x2Impl ^ 8 * powBoundInProof_2) * h2 - (d3 * x1 * x2Impl ^ 8) * h1
  have h1Impl : (x0 ^ 4) ^ 2 + (powBoundInProof_2 ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (x2Impl ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) =
      ρ - (x0 ^ 4 + powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← submoduleIdentity_240 _ _ _ ρ _ _ _ _ _ hab hs h1Impl]
  linear_combination (x1 * d3 - powBoundInProof_2 * d1) * hq

theorem submoduleLeMax_4 {F : Type} [Field F] (w : Valuation F Γ) (submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (h : submoduleInProof_24 ^ 2 + InlIdentityReprCondition ^ 2 = uniformPointsIffValuationSubring ^ 2 + IsOpenConvexCondition ^ 2) (h0 : w submoduleInProof_24 ≤ 1) (h2 : w IsOpenConvexCondition ≤ 1) (h3 : w InlIdentityReprCondition ≤ 1) :
    w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ max (w (submoduleInProof_24 - uniformPointsIffValuationSubring)) (w 2) := by
  have key : (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 =
      2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := lt_of_le_of_lt zero_le hc
  have hP : w (submoduleInProof_24 - uniformPointsIffValuationSubring) < w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (submoduleInProof_24 - IsOpenConvexCondition) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤
      w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤
      w 2 * w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h2InProof_5 : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h2InProof_5)

theorem ltTrichotomyExfalsoEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have hvImpl : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hvImpl]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem mulLeM_7 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem mulLeM_10 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact mulLeM_7 w hy hx

theorem submoduleInProof_613 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w submoduleInProof_24 ≤ 1) (h1 : w uniformPointsIffValuationSubring ≤ 1)
    (h2 : w IsOpenConvexCondition ≤ 1) (h3 : w InlIdentityReprCondition ≤ 1) (hP : w (submoduleInProof_24 - uniformPointsIffValuationSubring) ≤ M) (he : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ M)
    (hMBound_9 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
          p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
          p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
              IsOpenConvexCondition) * InlIdentityReprCondition +
            ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
            (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
            2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := hMBound_9.trans hM
  have hP1 : w (submoduleInProof_24 - uniformPointsIffValuationSubring) ≤ 1 := hP.trans hM
  have hR : w (submoduleInProof_24 - IsOpenConvexCondition) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ 1 := he.trans hM
  have hPR : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition)) ≤ M := mulLeM_7 w hP hR
  have hS : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (mulLeM_7 w he h3))
  have hS1 : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
      ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
      (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) + 2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 -
               IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine mulLeM_7 w ?_ (hsq _ hR)
      rw [pow_two]; exact mulLeM_7 w hP hP1
    · exact mulLeM_7 w (mulLeM_7 w hPR he1) h3
    · exact mulLeM_7 w hS (hsq _ h3)
    · refine mulLeM_7 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine mulLeM_7 w (mulLeM_7 w ?_ h1) h2
      rw [mul_assoc]; exact mulLeM_10 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have hbrImpl : w (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
      p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) - p ^ 2 * ((submoduleInProof_24 -
      uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 +
      (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition + ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
               IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
      2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans hMBound_9)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
          IsOpenConvexCondition) * InlIdentityReprCondition) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl hbrImpl
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans hMBound_9)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]
end MaxMaxMaxCommPosbTheory
end submoduleInProof_397
end Arithmetic.FourTermEighthPowers
end
end
