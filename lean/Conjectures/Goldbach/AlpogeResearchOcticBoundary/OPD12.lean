import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD11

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

theorem detFinThreeEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    maxWronskianRatio D w (resultantIffRoots s b) = maxWronskianRatio D w b := by
  cases s
  · simp [resultantIffRoots]
  · simpa [resultantIffRoots] using unfoldUnivIdentityEq_2 D w b

theorem detFinThreeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    maxWronskianRatio D w (subMemSubmodule a ζ (i, t)) = maxWronskianRatio D w (subMemSubmodule a ζ (i, t')) :=
  (detFinThreeEq_4 D w (evalEqZero_3 ζ i a) t).trans (detFinThreeEq_4 D w (evalEqZero_3 ζ i a) t').symm

theorem simpAllBIdentityEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : subMemSubmodule a ζ (i, t') = existsFrameFlat (subMemSubmodule a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [subMemSubmodule, resultantIffRoots, bIdentity_40]

theorem oneBound_324 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    firstPairValuationRatio w b ≤ 1 := by
  unfold firstPairValuationRatio
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem valueNeZero_605 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : maxCoordinateValuation w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem valueNeZero_678 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : firstPairValuationRatio w b ≠ 0 := by
  unfold firstPairValuationRatio
  refine div_ne_zero ?_ (valueNeZero_605 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem valueNeZero_425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    maxWronskianRatio D w b ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valueNeZero_605 w b h))
  have h1 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (coordinateWronskian D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem iffOfFalse {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : AtTopCondition x y :=
  ⟨iff_of_false hx hy, h⟩

theorem oneIdentity_275 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (i : Fin 3) (t t' : Bool) (httImpl : t ≠ t') (h : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t)))
    (h' : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t'))) : firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) = 1 := by
  have fl : subMemSubmodule a ζ (i, t') = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t' httImpl
  by_cases hl : firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : firstPairValuationRatio w (subMemSubmodule a ζ (i, t')) < 1
    · exact httImpl (congrArg Prod.snd (qIdentity_28 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [ToMultisetCondition, ite_eq_right hl', fl, bIdentity_40] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [ToMultisetCondition, ite_eq_right hl, ← fl] at h
    rw [ToMultisetCondition, ite_eq_right (by rw [h.1]; exact lt_irrefl 1), fl, bIdentity_40] at h'
    exact h'.1

theorem iffMaxNonnegative (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (i : Fin 3) (t : Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t))) :
    (∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) ∧ DisjointSubgroupEquivCondition D w δ (subMemSubmodule a ζ q)) ↔ DisjointSubgroupEquivCondition D w δ (subMemSubmodule a ζ (i, t)) := by
  have hCwImpl := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((hCwImpl (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : maxNonnegative_3 D w δ (subMemSubmodule a ζ (i, t')) = maxNonnegative_3 D w δ (subMemSubmodule a ζ (i, t)) :=
      ((hCwImpl (i, t')).2 hr).1.symm.trans ((hCwImpl (i, t)).2 h).1
    have hep : maxWronskianRatio D w (subMemSubmodule a ζ (i, t')) = maxWronskianRatio D w (subMemSubmodule a ζ (i, t)) := detFinThreeEq_2 D w a ζ i t' t
    have hem : firstPairValuationRatio w (subMemSubmodule a ζ (i, t')) = firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) := by
      by_cases httImpl : t' = t
      · rw [httImpl]
      · rw [oneIdentity_275 w δ a ζ hζ hs i t' t httImpl hr h,
          oneIdentity_275 w δ a ζ hζ hs i t t' (Ne.symm httImpl) h hr]
    unfold DisjointSubgroupEquivCondition at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem primrecSuccEqZero_123 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [primrecSucc]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity h1 h2, hx, hy, add_zero]

theorem primrecSuccEqZero_169 {x : Γ} (hx : primrecSucc x = 0) : primrecSucc x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_4 h1, hx, neg_zero]

theorem primrecSuccEqZero_114 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact primrecSuccEqZero_123 hx (primrecSuccEqZero_169 hy)

theorem primrecSuccEqZero_54 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := primrecSuccIdentity h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_123 ih hx

theorem primrecSuccEqZero_129 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem primrecSuccEqZero_128 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [primrecSucc]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact primrecSuccEqZero_129 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem nonnegativeNeZero_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    pairedWronskianRatio D w b ≠ 0 := by
  unfold pairedWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valueNeZero_605 w b h))
  have h1 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem maxNonnegativeEqPow {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b)
    (h : logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 b) = logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2)) :
    maxNonnegative_3 D S.finsuppStrictBound S.δ0 b = (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 := by
  have hw := S.hPrimrecSuccEqZero
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => hw _
  have hnn : primrecSucc (pairedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) (primrecSuccEqZero_54 hA 2)
  have hep : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => hw _) (primrecSuccEqZero_54 hA 2)
  have hem : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) hA
  have hnb : primrecSucc (eighthPowerGapRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (hw _) (primrecSuccEqZero_54 hA 8)
  have hpos : primrecSucc (weightedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_123 (primrecSuccEqZero_54 hep 4) (primrecSuccEqZero_54 hnb 2))
      (primrecSuccEqZero_123 (primrecSuccEqZero_54 hem 4)
        (primrecSuccEqZero_129 hnb (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54 hem 8))))
  have hz : primrecSucc (maxNonnegative_3 D S.finsuppStrictBound S.δ0 b) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_129 (primrecSuccEqZero_129 (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hnn hep) 2) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_54 (hw _) 2
    · simp [primrecSucc]
  have hr : primrecSucc ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) = 0 :=
    primrecSuccEqZero_54 (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hem hep) 2)) 2
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hb.atTopAlgebraMap 0 1 (by decide)
  have nz : maxNonnegative_3 D S.finsuppStrictBound S.δ0 b ≠ 0 := by
    have h1 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero_3 D _ b (hb.ne 0) hp)
        (valueNeZero_425 D _ b (hb.ne 0) hp))
    have h2 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ maxNonnegative_3 D S.finsuppStrictBound S.δ0 b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have finrankEqProd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (valueNeZero_678 _ b (hb.ne 0))
        (valueNeZero_425 D _ b (hb.ne 0) hp))))
  exact aEqB_16 nz finrankEqProd h (hz.trans hr.symm)

def IsAlgClosedCharZeroCondition_27 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), ValuationSubmonoidCondition → Choice → ForAllDataValCondition → z ^ 8 = -1 →
    SubMatrixRelEqCases D a → NumberFieldFinrankCondition_5 S a (algebraMap K F z) X →
    ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)) →
    maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)) =
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, t0)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
    ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
    logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) →
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X))

theorem maxIdentity_149 (polynomialPadicAlgCl_2 : IsAlgClosedCharZeroCondition_27) (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hMatrixGt_2 : ¬ ((∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ↔
      (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)))) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  set ζ := algebraMap K F z with aevalInProof_102
  have hζ : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ hs
  have hT0Impl := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, hq0Impl⟩ := h0
  obtain ⟨s1, hs1⟩ := (hT0Impl.2 d).2.2 i0 ⟨t0, hq0Impl⟩
  have e0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.1
  have mvPolynomialInProof_20 := ((carrierInProof_16 (i0, s1)).2 hs1).2.1
  have x0 := ((hC0Impl (i0, t0)).2 hq0Impl).1
  have constantCoeffDivisibility := ((carrierInProof_16 (i0, s1)).2 hs1).1
  rw [iffMaxNonnegative hC S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs i0 t0 hq0Impl,
    iffMaxNonnegative hC (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ hs i0 s1 hs1] at hMatrixGt_2
  unfold DisjointSubgroupEquivCondition at hMatrixGt_2
  have hScNeZero : SubMatrixRelEqCases D (subMemSubmodule a ζ (i0, t0)) := (hC0Impl (i0, t0)).1
  have hDetFinThree_23 : SubMatrixRelEqCases D (subMemSubmodule a ζ (i0, s1)) := (carrierInProof_16 (i0, s1)).1
  have locInProof_68 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1))) =
      logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))) := by
    rw [← x0, ← constantCoeffDivisibility]; exact (hT0Impl.2 d).2.1
  have hMaxNonnegativeDistinct : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0)) ≠ 0 := x0 ▸ hT0Impl.1
  have hMaxNonnegativeDistinct_2 : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1)) ≠ 0 := constantCoeffDivisibility ▸ (hT0Impl.2 d).1
  have sZ := iffOfFalse hMaxNonnegativeDistinct_2 hMaxNonnegativeDistinct locInProof_68
  have lem : logLeNatAbs (firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1))) = logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (maxInProof_111 (mapEqZeroSize S d) _).2
    · have filterIdentity_4 : subMemSubmodule a ζ (i0, s1) = existsFrameFlat (subMemSubmodule a ζ (i0, t0)) :=
        simpAllBIdentityEq a ζ i0 t0 s1 (Ne.symm hst)
      have existsNumberField_2 : subMemSubmodule a ζ (i0, t0) = existsFrameFlat (subMemSubmodule a ζ (i0, s1)) :=
        simpAllBIdentityEq a ζ i0 s1 t0 hst
      have key : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) = 1 ∧ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, s1)) = 1 := by
        by_cases hl : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) < 1
        · exfalso
          have hLdNonneg := oneStrictBound_86 S d _ hl
          by_cases hl' : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (qIdentity_28 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' hLdNonneg))
          · have r := hs1
            rw [ToMultisetCondition, ite_eq_right hl', ← existsNumberField_2] at r
            rw [r.1] at hLdNonneg
            exact lt_irrefl 1 hLdNonneg
        · have r := hq0Impl
          rw [ToMultisetCondition, ite_eq_right hl, ← filterIdentity_4] at r
          exact ⟨le_antisymm (oneBound_324 _ _) (not_lt.mp hl), r.1⟩
      rw [(maxInProof_111 (mapEqZeroSize S d) _).2, key.1, key.2]
  have powBoundInProof_305 : logLeNatAbs (maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) := by
    rw [(detFinThree_5 D (mapEqZeroSize S d) _).2, detFinThreeEq_2 D S.finsuppStrictBound a ζ i0 s1 t0]
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound _ (hScNeZero.ne 0)
  have hLeAntisymmIdentity_7 := valueNeZero_678 (S.w d) _ (hDetFinThree_23.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound _ (hScNeZero.ne 0) (hScNeZero.atTopAlgebraMap 0 1 (by decide))
  have hDetFinThree_18 := valueNeZero_425 D (S.w d) _ (hDetFinThree_23.ne 0) (hDetFinThree_23.atTopAlgebraMap 0 1 (by decide))
  have hValuationDistinct_39 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : AtTopCondition (S.w d 2) (S.finsuppStrictBound 2) := by rw [twoNeZeroSizeEq S d]; exact AtTopCondition.reflImpl _
  have matrixInProof_54 := (s2.mul (((iffOfFalse hLeAntisymmIdentity_7 matrixInj_2 lem).mul
    (iffOfFalse hDetFinThree_18 hDetFinThree_10 powBoundInProof_305)).pow 2)).pow 2
  have hPowDistinct_14 : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hValuationDistinct_39 (pow_ne_zero _ (mul_ne_zero matrixInj_2 hDetFinThree_10)))
  have oneNeZeroZeroLe : logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))) =
      logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))))
      (logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (xLtY hPowDistinct_14 l).le (detFinThreeLt sZ.symm matrixInProof_54.symm hPowDistinct_14 l).le) hMatrixGt_2
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (xLtY hMaxNonnegativeDistinct l))
        (not_le.mpr (detFinThreeLt matrixInProof_54.symm sZ.symm hMaxNonnegativeDistinct l))) hMatrixGt_2
  have hNotLtZero : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1))) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [locInProof_68, oneNeZeroZeroLe, matrixInProof_54.2]
  have pairIdentity : logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) (S.finsuppStrictBound 2 * X)) := by
    rw [e0, nonnegativeIdentity_6]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (maxNonnegativeEqPow S _ hScNeZero oneNeZeroZeroLe)) hd
  have fd : logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a ζ) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) (S.finsuppStrictBound 2 * X)) := by
    rw [mvPolynomialInProof_20, nonnegativeIdentity_6]
    split_ifs with hd
    · rfl
    · exact polynomialPadicAlgCl_2 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB hq0Impl
        (maxNonnegativeEqPow S _ hScNeZero oneNeZeroZeroLe) hs1 hd hNotLtZero
  rw [fd, pairIdentity]
  exact maxIdentity_194 (nonnegativeInProof_3 S a ζ d i0 s1 t0)

namespace MaxMaxMaxCommPosbTheory_2

def equivPerm_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![equivPerm_6 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3], equivPerm_8 D δ b]

def NonnegativeCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  SubMatrixRelEqCases D b ∧ (∀ i, w (b i) = maxCoordinateValuation w b) ∧ eighthPowerGapRatio w b ≤ w 4 ∧ pairedWronskianRatio D w b ≤ w 2 * maxWronskianRatio D w b ∧
    maxScaledMinorRatio D w δ b ≤ w 2 * maxWronskianRatio D w b

theorem zeroLeLeAntisymmLe {x y x' y' : Γ} (hx : AtTopCondition x x') (hy : AtTopCondition y y') (h0x : primrecSucc x' = 0)
    (hPrimrecSuccEqZero_9 : primrecSucc y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have hValueNonneg_37 : x' ≠ 0 := mt hx.1.mpr hx0
  have hSubtypeDistinct_2 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : logLeNatAbs x' ≤ logLeNatAbs y' := by rw [← hx.2, ← hy.2]; exact negLeNegIffLogLeLogLe hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (xLtY hSubtypeDistinct_2 l).le
  · exact (aEqB_16 hValueNonneg_37 hSubtypeDistinct_2 l (h0x.trans hPrimrecSuccEqZero_9.symm)).le

theorem powEqMul_42 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := mulBoundInProof_5 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem subIdentity_311 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  rw [div_eq_mul_inv, mulBoundInProof_5 hx (inv_ne_zero hy), logInvEq hy]; ring

theorem hcAndMax {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)) :
    IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) ∧ DisjointSubgroupEquivCondition D S.finsuppStrictBound (S.δ d) b := by
  have hw := S.hPrimrecSuccEqZero
  have hcAnd := mapEqZeroSize S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul ((hcAnd g).max (hcAnd h))) (hw _)
      (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_129 (hw _) (hw _))) (ap.add g h)
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul ((hcAnd g).mul (hcAnd h))) (hw _)
      (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_123 (hw _) (hw _))) (ap.mul g h)
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul (hcAnd _)) (hw _)
      (primrecSuccEqZero_123 (hw _) (hw _)) ap.prime
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hs.atTopAlgebraMap 0 1 (by decide)
  have he : firstPairValuationRatio S.finsuppStrictBound b ≠ 0 := valueNeZero_678 _ b (hs.ne 0)
  have hpz : maxWronskianRatio D S.finsuppStrictBound b ≠ 0 := valueNeZero_425 D _ b (hs.ne 0) hp
  have hnA : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := valueNeZero_605 _ b (hs.ne 0)
  have hn : eighthPowerGapRatio S.finsuppStrictBound b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have yEqElim : logLeNatAbs (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := mulBoundInProof_5 h1 h1
    rw [mul_one] at this; linarith
  have oneMemPow : primrecSucc (1 : Γ) = 0 := by simpa using hw 1
  have logLePow_5 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := yEqElim ▸ withZeroNeZeroIffExistsLt hw2Impl (hw _) oneMemPow h2
  have submoduleInProof_20 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hOneBound_37 : S.finsuppStrictBound 4 ≠ 0 := submoduleInProof_20 ▸ mul_ne_zero hw2Impl hw2Impl
  have hMulBoundIdentity_18 : logLeNatAbs (S.finsuppStrictBound 4) = 2 * logLeNatAbs (S.finsuppStrictBound 2) := by rw [submoduleInProof_20, mulBoundInProof_5 hw2Impl hw2Impl]; ring
  have hLe_93 : firstPairValuationRatio S.finsuppStrictBound b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ≠ 0 := mul_ne_zero he hpz
  have matrixInProof_54 : AtTopCondition ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)
      ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) :=
    ((hcAnd 2).mul (((maxInProof_111 hcAnd b).mul (detFinThree_5 D hcAnd b)).pow 2)).pow 2
  have finrankEqProd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hw2Impl (pow_ne_zero _ hep))
  have hNeInProof : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound b) ≠ logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b ^ 8) := by
    intro e
    have hMaxEqLtOfLtOfLe : max (eighthPowerGapRatio S.finsuppStrictBound b) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have hmxImpl : logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound b) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 8)) = logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound b) := by
      rw [maxIdentity_21 hn (mul_ne_zero hOneBound_37 hLe_93), mulBoundInProof_5 hOneBound_37 hLe_93, hMulBoundIdentity_18, ← e]
      exact max_eq_left (by linarith)
    have hDetFinThree_14 : weightedWronskianRatio D S.finsuppStrictBound b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) hMaxEqLtOfLtOfLe)
    have memOfValuationLeOne : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound b) = 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b) + 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound b) := by
      unfold weightedWronskianRatio
      rw [subIdentity_311 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) hMaxEqLtOfLtOfLe),
        mulBoundInProof_5 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), mulBoundInProof_5 (pow_ne_zero _ he) hMaxEqLtOfLtOfLe, hmxImpl,
        powEqMul_42 hpz, powEqMul_42 hn, powEqMul_42 he]
      rw [powEqMul_42 he] at e
      push_cast at e ⊢; linarith
    have lR : logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) =
        2 * logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b) + 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound b) := by
      rw [powEqMul_42 (mul_ne_zero hw2Impl (pow_ne_zero _ hep)),
        mulBoundInProof_5 hw2Impl (pow_ne_zero _ hep),
        powEqMul_42 hep, mulBoundInProof_5 he hpz]
      push_cast; ring
    have placeValuationIdentity := maxInProof_109 D hcAnd b
    have hNatDegreeLeN : weightedWronskianRatio D (S.w d) b ≤ maxNonnegative_3 D (S.w d) (S.δ d) b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
    have l := negLeNegIffLogLeLogLe (mt placeValuationIdentity.1.mp hDetFinThree_14) hNatDegreeLeN
    rw [placeValuationIdentity.2, valuationInProof_93, matrixInProof_54.2, memOfValuationLeOne, lR] at l
    linarith
  have hE : AtTopCondition (if eighthPowerGapRatio (S.w d) b < firstPairValuationRatio (S.w d) b ^ 8 then S.w d (equivPermLam_2 D (S.δ d) b) ^ 2 else 0)
      (if eighthPowerGapRatio S.finsuppStrictBound b < firstPairValuationRatio S.finsuppStrictBound b ^ 8 then S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b) ^ 2 else 0) := by
    have isUnitEqMul := detFinThree_4 hcAnd b
    have starIdentity_2 := (maxInProof_111 hcAnd b).pow 8
    rcases lt_or_gt_of_ne hNeInProof with l | l
    · rw [ite_eq_left (detFinThreeLt isUnitEqMul.symm starIdentity_2.symm hLe_93 l), ite_eq_left (xLtY hLe_93 l)]
      exact (hcAnd _).pow 2
    · rw [ite_eq_right (not_lt.mpr (detFinThreeLt starIdentity_2.symm isUnitEqMul.symm hn l).le),
        ite_eq_right (not_lt.mpr (xLtY hn l).le)]
      exact AtTopCondition.reflImpl 0
  have sZ : AtTopCondition (maxNonnegative_3 D (S.w d) (S.δ d) b) (maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b) := by
    unfold maxNonnegative_3
    exact ((((nonnegativeInProof_7 D hcAnd b).mul (detFinThree_5 D hcAnd b)).pow 2).max (maxInProof_109 D hcAnd b)).max hE
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => hw _
  have hnn : primrecSucc (pairedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) (primrecSuccEqZero_54 hA 2)
  have hValueNeZero_27 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => hw _) (primrecSuccEqZero_54 hA 2)
  have hem : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) hA
  have hnb : primrecSucc (eighthPowerGapRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (hw _) (primrecSuccEqZero_54 hA 8)
  have hpos : primrecSucc (weightedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_123 (primrecSuccEqZero_54 hValueNeZero_27 4) (primrecSuccEqZero_54 hnb 2))
      (primrecSuccEqZero_123 (primrecSuccEqZero_54 hem 4)
        (primrecSuccEqZero_129 hnb (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54 hem 8))))
  have hz : primrecSucc (maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_129 (primrecSuccEqZero_129 (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hnn hValueNeZero_27) 2) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_54 (hw _) 2
    · simp [primrecSucc]
  have hr : primrecSucc ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) = 0 :=
    primrecSuccEqZero_54 (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hem hValueNeZero_27) 2)) 2
  have nz : maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b ≠ 0 := by
    have h1 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero_3 D _ b (hs.ne 0) hp) hpz)
    have h3 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold DisjointSubgroupEquivCondition
  exact le_of_eq (aEqB_16 nz finrankEqProd (by rw [← sZ.2, valuationInProof_93, matrixInProof_54.2]) (hz.trans hr.symm))

theorem detFinThree_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)) :
    IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) ∧ DisjointSubgroupEquivCondition D S.finsuppStrictBound (S.δ d) b :=
  hcAndMax S d b hs valuationInProof_93

theorem equivPermIdentity_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) k = deletedCoordinateMinor D b (δ ∘ b) (equivPerm_48 k) := by
  fin_cases k <;>
    simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, equivPerm_48, Fin.succAbove] <;> ring

theorem equivPermUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat b) = maxScaledMinorRatio D w δ b := by
  have h : scaledMinorValuationRatio D w δ (existsFrameFlat b) = fun k => scaledMinorValuationRatio D w δ b (equivPerm_48 k) := by
    funext k
    unfold scaledMinorValuationRatio scaledDifferentialMinor
    rw [univIdentityEquivPermEq_2, equivPermIdentity_37]
  unfold maxScaledMinorRatio
  rw [h]
  exact univIdentity_91 equivPerm_48 (scaledMinorValuationRatio D w δ b)

theorem equivPermLinearCombinationEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  have h : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold eighthPowerGapRatio
  rw [univIdentityEquivPermEq_2, h]

theorem nonnegativeIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [univIdentityEquivPermEq_2, max_comm]
  rfl

theorem xLeY_12 {x y : Γ} (hy : y ≠ 0) (subringIdentity_59 : primrecSucc x = 0) (hPrimrecSuccEqZero_6 : primrecSucc y = 0)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (xLtY hy l).le
  · exact (aEqB_16 hx hy l (subringIdentity_59.trans hPrimrecSuccEqZero_6.symm)).le

theorem algebraMapIdentity_557 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h0 : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)))
    (hd : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 ∧
             ToMultisetCondition D S.finsuppStrictBound (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∨
      (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 ∧
        firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) <
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ∧
        scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 ≤
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with aevalInProof_102
  have hζ : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs
  have hsbImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ (i, t)) := (hC0Impl (i, t)).1
  have hResidue_2 : SubMatrixRelEqCases D (subMemSubmodule a ζ (i, t0)) := (hC0Impl (i, t0)).1
  have hA0Impl : primrecSucc (maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t))) = 0 := primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound _ (hsbImpl.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound _ (hsbImpl.ne 0) (hsbImpl.atTopAlgebraMap 0 1 (by decide))
  have hDetFinThree_24 := valueNeZero_605 S.finsuppStrictBound _ (hsbImpl.ne 0)
  by_cases hl : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < 1
  · right
    have httImpl : t = t0 := by
      by_contra httImpl
      have fl : subMemSubmodule a ζ (i, t0) = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t0 httImpl
      by_cases hAlgebraMapNeZero : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t0)) < 1
      · exact httImpl (congrArg Prod.snd (qIdentity_28 S.finsuppStrictBound a ζ hζ hs (i, t) (i, t0) hl hAlgebraMapNeZero))
      · have r := h0
        rw [ToMultisetCondition, ite_eq_right hAlgebraMapNeZero, fl, bIdentity_40] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst httImpl
    have tendstoGtAtTop := h0
    rw [ToMultisetCondition, ite_eq_left hl] at tendstoGtAtTop
    have hLdNonneg := oneStrictBound_86 S d _ hl
    have fractionRingAlgebraMap := hd
    rw [ToMultisetCondition, ite_eq_left hLdNonneg] at fractionRingAlgebraMap
    refine ⟨hl, tendstoGtAtTop.1, ?_⟩
    by_cases hm : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) (subMemSubmodule a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have smImpl := detFinThree_11 D (mapEqZeroSize S d) (S.δ d) (subMemSubmodule a ζ (i, t)) 2
    have starIdentity_2 := (maxInProof_111 (mapEqZeroSize S d) (subMemSubmodule a ζ (i, t))).mul
      (detFinThree_5 D (mapEqZeroSize S d) (subMemSubmodule a ζ (i, t)))
    have hmdImpl : scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, t)) 2 ≠ 0 := mt smImpl.1.mp hm
    have l := negLeNegIffLogLeLogLe hmdImpl fractionRingAlgebraMap.2.le
    rw [smImpl.2, starIdentity_2.2] at l
    exact xLeY_12 (mul_ne_zero matrixInj_2 hDetFinThree_10)
      (primrecSuccEqZero_114 (S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA0Impl 3))
      (primrecSuccEqZero_123 (primrecSuccEqZero_114 (primrecSuccEqZero_129 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) hA0Impl)
        (primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA0Impl 2)))
      l
  · left
    have he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) = 1 := le_antisymm (oneBound_324 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have hAlgebraMapNeZero : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t0)) < 1 := by
      by_cases httImpl : t = t0
      · rw [← httImpl]; exact hl
      intro hAlgebraMapNeZero
      have fl : subMemSubmodule a ζ (i, t0) = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t0 httImpl
      have hLdNonneg := oneStrictBound_86 S d _ hAlgebraMapNeZero
      by_cases hl' : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i, t)) < 1
      · exact httImpl (congrArg Prod.snd (qIdentity_28 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' hLdNonneg))
      · have r := hd
        rw [ToMultisetCondition, ite_eq_right hl', ← fl] at r
        rw [r.1] at hLdNonneg
        exact lt_irrefl 1 hLdNonneg
    have tendstoGtAtTop := h0
    rw [ToMultisetCondition, ite_eq_right hAlgebraMapNeZero] at tendstoGtAtTop
    have P : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a ζ (i, t))) = 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < 1 ∧
        pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ∧
        maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) := by
      by_cases httImpl : t = t0
      · rw [httImpl]; exact tendstoGtAtTop
      have fl : subMemSubmodule a ζ (i, t) = existsFrameFlat (subMemSubmodule a ζ (i, t0)) :=
        simpAllBIdentityEq a ζ i t0 t (Ne.symm httImpl)
      rw [fl, bIdentity_40, equivPermLinearCombinationEq _ _ hResidue_2.eq, nonnegativeIdentity_26,
        unfoldUnivIdentityEq_2, equivPermUnfoldEq]
      exact ⟨le_antisymm (oneBound_324 _ _) (not_lt.mp hAlgebraMapNeZero), tendstoGtAtTop.2.1, tendstoGtAtTop.2.2.1, tendstoGtAtTop.2.2.2⟩
    rw [ToMultisetCondition, ite_eq_right hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have hPowIdentity_600 : 0 < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 hDetFinThree_24))
    have hN : 0 < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero hDetFinThree_10 (pow_ne_zero 3 hDetFinThree_24)))
    have h8Impl : S.finsuppStrictBound 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold maxScaledMinorRatio
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm hDetFinThree_10)))).mpr
      fun k _ => ?_
    have hk0Impl : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t)) k < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold scaledMinorValuationRatio at hk0Impl ⊢
    rw [div_lt_iff₀ hPowIdentity_600] at hk0Impl ⊢
    have hsplit : scaledDifferentialMinor D (S.δ d) (subMemSubmodule a ζ (i, t)) k =
        (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a ζ (i, t)) k - scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (i, t)) k) +
          scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hk0Impl)
    exact lt_of_le_of_lt (subLePow_10 S d _ k) (mul_lt_of_lt_one_left hN h8Impl)

theorem ltOrEqOfLeHxEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem maxIdentity_266 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem nonnegativeInProof_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b ∧ eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8 ∧
      (firstPairValuationRatio w b < 1 → w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b) ∧
      (firstPairValuationRatio w b = 1 → firstPairValuationRatio w (existsFrameFlat b) = 1 → eighthPowerGapRatio w b < 1 → ∀ i, w (b i) = maxCoordinateValuation w b) := by
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hLamMembership : 0 < maxCoordinateValuation w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b (hs.ne 0)
  have hep : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : eighthPowerGapRatio w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := maxIdentity_266 w b
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have hz1Impl : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : weightedWronskianRatio D w b ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold DisjointSubgroupEquivCondition at algebraMapInProof_156
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ (w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 := by
      have e : (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 =
          (w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 := by
        rw [mul_pow (firstPairValuationRatio w b), pow_two (maxWronskianRatio D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans hz1Impl algebraMapInProof_156
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * firstPairValuationRatio w b ^ 8 ≤ eighthPowerGapRatio w b
    · have hp := le_trans hz2 algebraMapInProof_156
      unfold weightedWronskianRatio at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : eighthPowerGapRatio w b * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) = maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * firstPairValuationRatio w b ^ 8 * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) =
          (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 * (firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b) := by
        have e8 : firstPairValuationRatio w b ^ 8 = firstPairValuationRatio w b ^ 4 * firstPairValuationRatio w b ^ 4 := by rw [← pow_add]
        rw [h4, e8]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold firstPairValuationRatio at h1
    rw [div_lt_one₀ hLamMembership] at h1
    have hm : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rw [← hPowEqLtOfLeOfNe]
      unfold eighthPowerDifference
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact ltOrEqOfLeHxEq w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold firstPairValuationRatio at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [univIdentityEquivPermEq_2, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b at h2
    unfold eighthPowerGapRatio at h3
    rw [div_lt_one₀ (pow_pos hLamMembership 8)] at h3
    have p1 := ltOrEqOfLeHxEq w (hle 0) (hle 1) h1 h3
    rw [hPowEqLtOfLeOfNe] at h3
    have p2 := ltOrEqOfLeHxEq w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def toFunExp_2 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (logLeNatAbs x)
  map_zero' := ite_eq_left rfl
  map_one' := by
    rw [ite_eq_right one_ne_zero]
    have : logLeNatAbs (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, ofLexIdentity_13]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy, mulBoundInProof_5 hx hy, Real.exp_add]

theorem valueNonneg_301 (x : Γ) : 0 ≤ toFunExp_2 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (logLeNatAbs x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem valuePos_210 {x : Γ} (hx : x ≠ 0) : 0 < toFunExp_2 x := by
  show 0 < (if x = 0 then 0 else Real.exp (logLeNatAbs x))
  rw [ite_eq_right hx]; exact Real.exp_pos _

theorem mapZeroValueNonnegLe {x y : Γ} (h : x ≤ y) : toFunExp_2 x ≤ toFunExp_2 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact valueNonneg_301 y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (logLeNatAbs x)) ≤ (if y = 0 then 0 else Real.exp (logLeNatAbs y))
  rw [ite_eq_right hx, ite_eq_right hy]
  exact Real.exp_le_exp.mpr (negLeNegIffLogLeLogLe hx h)

theorem maxIdentity_128 (x y : Γ) :
    toFunExp_2 (max x y) = max (toFunExp_2 x) (toFunExp_2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mapZeroValueNonnegLe h)]
  · rw [max_eq_left h, max_eq_left (mapZeroValueNonnegLe h)]

theorem xLeY_17 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0)
    (h : toFunExp_2 x ≤ toFunExp_2 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (valuePos_210 hx0))
  have h' : Real.exp (logLeNatAbs x) ≤ Real.exp (logLeNatAbs y) := by
    have e1 : toFunExp_2 x = Real.exp (logLeNatAbs x) := ite_eq_right hx0
    have e2 : toFunExp_2 y = Real.exp (logLeNatAbs y) := ite_eq_right hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (xLtY hy0 hl).le
  · exact (aEqB_16 hx0 hy0 hl (hx.trans hy.symm)).le

theorem addLeMax_37 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    toFunExp_2 (w (x + y)) ≤ max (toFunExp_2 (w x)) (toFunExp_2 (w y)) := by
  rw [← maxIdentity_128]; exact mapZeroValueNonnegLe (Valuation.map_add _ _ _)

theorem subLeMax_29 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    toFunExp_2 (w (x - y)) ≤ max (toFunExp_2 (w x)) (toFunExp_2 (w y)) := by
  rw [← maxIdentity_128]; exact mapZeroValueNonnegLe (Valuation.map_sub _ _ _)

theorem mulBoundInProof_494 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem powBoundInProof_1895 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (mulBoundInProof_494 w δ hap (pow_ne_zero k hx) hx) ih

theorem symbolIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    scaledDifferentialMinor D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor symbol lam coordinateWronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = detIsHomogeneous
  field_simp
  ring

theorem lamIdentity_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (ofMulPow_2 : (2 : F) ≠ 0) (hAddLeArithmetic : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    equivPermLam_2 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero hAddLeArithmetic (pow_ne_zero 8 h1)
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold eighthPowerDifference; field_simp
  have hbe : eighthPowerDifference b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold equivPermLam_2
  rw [hg, hbe]
  unfold symbol lam coordinateWronskian
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = detIsHomogeneous
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem univIdentity_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b)
    (hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b)
    (hm : toFunExp_2 (w (b 1)) = toFunExp_2 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) = w (coordinateWronskian D b 3 1) := by
  have hNeInProof := hs.ne
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hDetFinThree_28 := hNeInProof 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 ≤ toFunExp_2 (w 2) := hnon _
  have hn : 0 < toFunExp_2 (w (b 3)) := valuePos_210 (hw hDetFinThree_28)
  have hm0 : 0 < toFunExp_2 (w (b 0)) := valuePos_210 (hw hb0Impl)
  have hle0 : toFunExp_2 (w (b 0)) ≤ toFunExp_2 (w (b 3)) := by
    rw [coeffInProof_53]
    exact mapZeroValueNonnegLe (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, toFunExp_2 (w (coordinateWronskian D b j i)) = toFunExp_2 (w (coordinateWronskian D b i j)) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hdiag : ∀ i, coordinateWronskian D b i i = 0 := fun i => by unfold coordinateWronskian; ring
  have hISupNonnegIdentity : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.atTopAlgebraMap 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have hPv := valuePos_210 hISupNonnegIdentity
  have hMaxBound_11 : max (toFunExp_2 (w (coordinateWronskian D b 0 1))) (toFunExp_2 (w (coordinateWronskian D b 2 3))) ≤
      toFunExp_2 (w 2) * (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 *
          toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    have h := mapZeroValueNonnegLe hnn
    unfold pairedWronskianRatio firstPairValuationRatio maxWronskianRatio at h
    rw [← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hDivLeOneOfLeIdentity : toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) ≤ 1 := div_le_one_of_le₀ hle0
      hn.le
  have hmn0 : 0 < toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) := div_pos hm0 hn
  have hPowBound_94 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ toFunExp_2 (w 2) * toFunExp_2
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (hMaxBound_11.trans ?_)
    have : (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hDivLeOneOfLeIdentity
    calc _ = toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (coordinateWronskian D b q.1 q.2)) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) this
  have hPowBound_93 : toFunExp_2 (w (coordinateWronskian D b 2 3)) ≤ toFunExp_2 (w 2) * toFunExp_2
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (hMaxBound_11.trans ?_)
    have : (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hDivLeOneOfLeIdentity
    calc _ = toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (coordinateWronskian D b q.1 q.2)) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) this
  have hDetFinThree_41 : toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * toFunExp_2 (w (coordinateWronskian D
      b 0 1)) ≤
      toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans hMaxBound_11
    have e : toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * (toFunExp_2 (w 2) *
        (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 * toFunExp_2
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))) =
        toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
            b q.1 q.2)) * (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) := by
      field_simp
    calc _ ≤ toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * (toFunExp_2 (w 2) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 * toFunExp_2
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) hDivLeOneOfLeIdentity
  have hnnInProof_2 : toFunExp_2 (w (b 2)) = toFunExp_2 (w (b 3)) := by rw [hb2, coeffInProof_53]
  have hAddCommIdentity : toFunExp_2 (w (coordinateWronskian D b 1 2)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 1 2 = b 1 / b 3 * coordinateWronskian D b 3 2 + b 2 / b 3 * coordinateWronskian D b 1 3 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 1 / b 3 * coordinateWronskian D b 3 2) (b 2 / b 3 * coordinateWronskian D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hnnInProof_2, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) hDivLeOneOfLeIdentity).trans hPowBound_93)
  have hLinearCombinationIdentity : toFunExp_2 (w (coordinateWronskian D b 0 3)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 0 3 = b 0 / b 1 * coordinateWronskian D b 1 3 + b 3 / b 1 * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 0 / b 1 * coordinateWronskian D b 1 3) (b 3 / b 1 * coordinateWronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right hDetFinThree_41))
  have hLinearCombinationIdentity_2 : toFunExp_2 (w (coordinateWronskian D b 0 2)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 0 2 = b 0 / b 1 * coordinateWronskian D b 1 2 + b 2 / b 1 * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 0 / b 1 * coordinateWronskian D b 1 2) (b 2 / b 1 * coordinateWronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hnnInProof_2, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le hAddCommIdentity (le_max_of_le_right hDetFinThree_41))
  have hLtInProof_14 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_of_le_right hPowBound_94
  have hProdsEqCardImageLe : toFunExp_2 (w (coordinateWronskian D b 2 3)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_of_le_right hPowBound_93
  have hSubEqValuation_2 : toFunExp_2 (w (coordinateWronskian D b 3 1)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      toFunExp_2 (w (coordinateWronskian D b i j)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1))) (toFunExp_2
          (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rwa [hanti])
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  have hPle : toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
      toFunExp_2 (w (coordinateWronskian D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (coordinateWronskian D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right ht1Impl hPv]
  exact
    le_antisymm (Finset.sup_le fun q _ => xLeY_17 (subgroupZMod_3 _) (subgroupZMod_3 _)
      ((mapZeroValueNonnegLe (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ q))).trans hPle))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem powBoundInProof_1769 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (A : F) (detFinThree_26 : toFunExp_2 (w A) = 1)
    (detFinThree_22 : toFunExp_2 (w (A ^ 8 - 1)) ≤ toFunExp_2 (w 2) ^ 2) :
    toFunExp_2 (w (A ^ 4 - 1)) ≤ toFunExp_2 (w 2) ∧
      toFunExp_2 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ toFunExp_2
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 ≤ toFunExp_2 (w 2) := hnon _
  have idealMembershipAddBound : toFunExp_2 (w 4) = toFunExp_2 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ toFunExp_2 (w (A - 1)) := by
      have h := mapZeroValueNonnegLe (not_lt.mp hc); rwa [map_one] at h
    have u1 := subLeMax_29 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ toFunExp_2 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have primrecGtUnpair := subLeMax_29 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, detFinThree_26, mul_one] at primrecGtUnpair
    have p2 : 1 ≤ toFunExp_2 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp primrecGtUnpair with h | h <;> nlinarith
    have u4 := subLeMax_29 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, detFinThree_26, one_pow, mul_one] at u4
    have primrecGtPair : 1 ≤ toFunExp_2 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (toFunExp_2 (w (A - 1)) *
          toFunExp_2 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have e8 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [e8, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at detFinThree_22
    have q1Impl := one_le_mul_of_one_le_of_one_le ha p1
    have q2Impl := one_le_mul_of_one_le_of_one_le q1Impl p2
    have q3Impl := one_le_mul_of_one_le_of_one_le q2Impl primrecGtPair
    nlinarith
  have hA1' : toFunExp_2 (w (A - 1)) ≤ 1 := by
    have h := mapZeroValueNonnegLe hA1.le; rwa [map_one] at h
  have hAddIdentity_134 : toFunExp_2 (w (A + 1)) ≤ 1 := by
    have u := addLeMax_37 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le hA1' ht1Impl.le)
  have hy : toFunExp_2 (w (A ^ 4 - 1)) ≤ toFunExp_2 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := subLeMax_29 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at detFinThree_22
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have hAlgebraMapMembership : toFunExp_2 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ toFunExp_2 (w 2) := by
    have h := mapZeroValueNonnegLe hE
    rw [maxIdentity_128, maxIdentity_128, idealMembershipAddBound,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := (mul_le_of_le_one_left (hnon _) hA1').trans hAddIdentity_134
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, hAlgebraMapMembership⟩

theorem powBoundInProof_1205 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := mulBoundInProof_494 w δ hap (pow_ne_zero 8 hx) hy
  have v := powBoundInProof_1895 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem powBoundInProof_1013 {t m n p s valuationLtOne_3 r a invPosCastPosLt e2 e3Impl Q : ℝ} (ht0Impl : 0 < t) (ht1Impl : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : valuationLtOne_3 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (hZImpl : (m / n) ^ 4 * (p / (m * n)) * s ≤ max valuationLtOne_3 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (hPowBound_94 : invPosCastPosLt ≤ t * (m / n) ^ 2 * p) (ha : a = invPosCastPosLt / (m * m)) (he2Impl : e2 ≤ t) (hExpIdentity_2 : e3Impl ≤ t)
    (hE2Nonneg_3 : 0 ≤ e2) (hValueNonneg_153 : 0 ≤ e3Impl)
    (hQ : Q ≤ max s (t ^ 2 * max (a * e3Impl) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (hZImpl.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine hPowBound_94.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have htlImpl : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * e3Impl ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' hExpIdentity_2 hValueNonneg_153 htlImpl).trans (mul_le_of_le_one_right htlImpl ht1Impl.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left he2Impl hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * e3Impl) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le hE2Nonneg_3)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem mulBoundInProof_330 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hs : SubMatrixRelEqCases D b) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b := by
  have hNeInProof := hs.ne
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hDetFinThree_25 := hNeInProof 2
  have hDetFinThree_28 := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := nonnegativeInProof_6 D w δ b hs algebraMapInProof_156
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < toFunExp_2 (w x) :=
    fun hx => valuePos_210 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 < toFunExp_2 (w 2) := hpos ofMulPow_2
  have idealMembershipAddBound : toFunExp_2 (w 4) = toFunExp_2 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < toFunExp_2 (w (b 3)) := hpos hDetFinThree_28
  have hm0 : 0 < toFunExp_2 (w (b 0)) := hpos hb0Impl
  have hm1 : 0 < toFunExp_2 (w (b 1)) := hpos hb1
  have hle0 : toFunExp_2 (w (b 0)) ≤ toFunExp_2 (w (b 3)) := by
    rw [coeffInProof_53]
    exact mapZeroValueNonnegLe (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have hEmNeZero : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b hb0Impl
  have hMulLeT_3 : toFunExp_2 (w (eighthPowerDifference b)) ≤ toFunExp_2 (w 2) ^ 2 *
      max (toFunExp_2 (w (b 0))) (toFunExp_2 (w (b 1))) ^ 8 := by
    have h := mapZeroValueNonnegLe hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, idealMembershipAddBound] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : toFunExp_2 (w (b 1)) = toFunExp_2 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - eighthPowerDifference b := by unfold eighthPowerDifference; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + eighthPowerDifference b := by unfold eighthPowerDifference; ring
    have u1 := subLeMax_29 w (b 0 ^ 8) (eighthPowerDifference b)
    have u0 := addLeMax_37 w (b 1 ^ 8) (eighthPowerDifference b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (toFunExp_2 (w (b 0))) (toFunExp_2 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at hMulLeT_3
      have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at hMulLeT_3
      have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at hMulLeT_3

  have detFinThree_26 : toFunExp_2 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have hAddLeArithmetic : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have eXImpl : (b 0 / b 1) ^ 8 - 1 = eighthPowerDifference b / b 1 ^ 8 := by unfold eighthPowerDifference; field_simp
  have hClosedBallMembership : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [eXImpl]; exact div_ne_zero hAddLeArithmetic (pow_ne_zero 8 hb1)
  have detFinThree_22 : toFunExp_2 (w ((b 0 / b 1) ^ 8 - 1)) ≤ toFunExp_2 (w 2) ^ 2 := by
    rw [eXImpl, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact hMulLeT_3
  obtain ⟨hy, hAlgebraMapMembership⟩ := powBoundInProof_1769 (K := K) hR w δ h2 hap subgroupZMod_3 (b 0 / b 1) detFinThree_26 detFinThree_22
  have listHeightLog : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hDetFinThree_28
  have he1 := powBoundInProof_1205 w δ hap listHeightLog hClosedBallMembership
  have he2Impl : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := mulBoundInProof_494 w δ hap (div_ne_zero hb0Impl hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have hExpIdentity_2 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := mulBoundInProof_494 w δ hap listHeightLog hDetFinThree_28
    rwa [div_mul_cancel₀ _ hDetFinThree_28] at u

  have hsup := univIdentity_88 D w b h2 subgroupZMod_3 hs hb2 coeffInProof_53 hnn hm
  have hSymbol_8 : 0 < toFunExp_2 (w (coordinateWronskian D b 3 1)) := hpos (hs.atTopAlgebraMap 3 1 (by decide))
  have hlt : eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 := by
    by_contra hc
    have h := mapZeroValueNonnegLe ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, idealMembershipAddBound] at h
    have hp := pow_pos (valuePos_210 hEmNeZero) 8
    have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold DisjointSubgroupEquivCondition at algebraMapInProof_156
  have hz : w (equivPermLam_2 D δ b) ^ 2 ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 :=
    le_trans (by unfold maxNonnegative_3; rw [ite_eq_left hlt]; exact le_max_right _ _) algebraMapInProof_156
  have hem : toFunExp_2 (firstPairValuationRatio w b) = toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) :=
      by
    unfold firstPairValuationRatio; rw [← coeffInProof_53, map_div₀, maxIdentity_128, hm, max_self]
  have hep : toFunExp_2 (maxWronskianRatio D w b) = toFunExp_2 (w (coordinateWronskian D b 3 1)) / toFunExp_2 (w
      (b 3)) ^ 2 := by
    unfold maxWronskianRatio; rw [hsup, ← coeffInProof_53, map_div₀, map_pow]
  have hMulBound_70 : toFunExp_2 (w (equivPermLam_2 D δ b)) ≤ toFunExp_2 (w 2) * (toFunExp_2 (w (b
      0)) / toFunExp_2 (w (b 3)) *
      (toFunExp_2 (w (coordinateWronskian D b 3 1)) / toFunExp_2 (w (b 3)) ^ 2)) ^ 2 := by
    have h := mapZeroValueNonnegLe hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg ht0Impl.le (sq_nonneg _)) two_ne_zero).mp h
  have hMaxBound_11 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ toFunExp_2 (w 2) * (toFunExp_2 (w (b
      0)) / toFunExp_2 (w (b 3))) ^ 2 *
      toFunExp_2 (w (coordinateWronskian D b 3 1)) := by
    have h := mapZeroValueNonnegLe hnn
    unfold pairedWronskianRatio firstPairValuationRatio maxWronskianRatio at h
    rw [hsup, ← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : toFunExp_2 (w (lam D b)) = toFunExp_2 (w (coordinateWronskian D b 3 1)) / (toFunExp_2
      (w (b 0)) * toFunExp_2 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : toFunExp_2 (w (coordinateWronskian D b 1 0 / (b 0 * b 1))) =
      toFunExp_2 (w (coordinateWronskian D b 0 1)) / (toFunExp_2 (w (b 0)) * toFunExp_2 (w (b 0)))
          := by
    rw [show coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have hAddEqEq := mapZeroValueNonnegLe he1
  have hDetFinThree_8 := mapZeroValueNonnegLe he2Impl
  have hDetFinThree_32 := mapZeroValueNonnegLe hExpIdentity_2
  have hI2 := lamIdentity_126 D δ b hb1 hDetFinThree_28 ofMulPow_2 hAddLeArithmetic
  have hI1 := symbolIdentity_2 D δ b hb0Impl hb1 hDetFinThree_28
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = mvPolynomialInProof_18 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 hAlgebraMapMembership
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 hAddEqEq
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 hDetFinThree_8
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = e3Impl at hI1 hDetFinThree_32
  have hZImpl : toFunExp_2 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * mvPolynomialInProof_18)) ≤
      max (toFunExp_2 (w (equivPermLam_2 D δ b))) (toFunExp_2 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := subLeMax_29 w (equivPermLam_2 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : toFunExp_2 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      toFunExp_2 (w 2) := by
    have u := addLeMax_37 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := addLeMax_37 w ((b 0 / b 1) ^ 4 - 1) E
    have x : toFunExp_2 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ toFunExp_2 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ ht0Impl]
      have := mul_le_mul detFinThree_22 hAddEqEq (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy hAlgebraMapMembership)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at hZImpl

  have hM : toFunExp_2 (w (-mvPolynomialInProof_18 + 4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl - lam D b * e2))) ≤
      max (toFunExp_2 (w mvPolynomialInProof_18)) (toFunExp_2 (w 2) ^ 2 * max (toFunExp_2 (w (coordinateWronskian D b
          1 0 / (b 0 * b 1))) *
        toFunExp_2 (w e3Impl)) (toFunExp_2 (w (lam D b)) * toFunExp_2 (w e2))) := by
    have u := addLeMax_37 w (-mvPolynomialInProof_18) (4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl - lam D b * e2))
    have v := subLeMax_29 w (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, idealMembershipAddBound] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold scaledMinorValuationRatio firstPairValuationRatio maxWronskianRatio
  rw [hsup, ← coeffInProof_53]
  refine xLeY_17 (primrecSuccEqZero_114 (subgroupZMod_3 _) (primrecSuccEqZero_54 (subgroupZMod_3 _) 3))
    (primrecSuccEqZero_123 (primrecSuccEqZero_123 (subgroupZMod_3 2) (primrecSuccEqZero_114
      (primrecSuccEqZero_129 (subgroupZMod_3 _) (subgroupZMod_3 _)) (subgroupZMod_3 _))) (primrecSuccEqZero_114 (subgroupZMod_3 _)
        (primrecSuccEqZero_54 (subgroupZMod_3 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self]
  exact powBoundInProof_1013 ht0Impl ht1Impl hm0 hn hle0 hSymbol_8 hRb hMulBound_70 hZImpl hMaxBound_11 rfl hDetFinThree_8 hDetFinThree_32
    (hnon _) (hnon _) hM

theorem mulBoundInProof_464 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b := by
  exact mulBoundInProof_330 hR D w δ b h2 hap subgroupZMod_3 hs hb2 coeffInProof_53 algebraMapInProof_156

theorem maxBound_185 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem powIdentity_1097 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (h2 : w 2 < 1) (hnn : pairedWronskianRatio D w b ≤ w 2 * maxWronskianRatio D w b) :
    w (coordinateWronskian D b 3 1) = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hn2 : maxCoordinateValuation w b ^ 2 ≠ 0 := pow_ne_zero 2 hn0Impl
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 = M := by rw [maxWronskianRatio, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have hM0Impl : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))) hn2
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hsmImpl : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [pairedWronskianRatio, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have hMBound_9 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr hM0Impl) h2
  have h01Impl : w (coordinateWronskian D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) hsmImpl) hMBound_9
  have h23 : w (coordinateWronskian D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) hsmImpl) hMBound_9
  have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h8Impl
  have hc : ∀ i, w (b i ^ 7) = maxCoordinateValuation w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have hcnImpl : ∀ i, w (-(b i ^ 7)) = maxCoordinateValuation w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have hPowEqPowPos_6 : maxCoordinateValuation w b ^ 7 ≠ 0 := pow_ne_zero 7 hn0Impl
  have hPowBound_74 : w (coordinateWronskian D b 3 0) < M := by
    have e : b 0 ^ 7 * coordinateWronskian D b 3 0 = b 1 ^ 7 * coordinateWronskian D b 3 1 + b 2 ^ 7 * coordinateWronskian D b 3 2 := by
      unfold coordinateWronskian; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [hMulMemAdjoin]; exact h23
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) < M := by
    have e : b 2 ^ 7 * coordinateWronskian D b 0 2 = b 3 ^ 7 * coordinateWronskian D b 0 3 + -(b 1 ^ 7) * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 2) (hc 3) (hcnImpl 1)) (max_lt ?_ h01Impl)
    rw [hMulMemAdjoin]; exact hPowBound_74
  have h12 : w (coordinateWronskian D b 1 2) < M := by
    have e : b 2 ^ 7 * coordinateWronskian D b 1 2 = b 3 ^ 7 * coordinateWronskian D b 1 3 + b 0 ^ 7 * coordinateWronskian D b 1 0 := by
      unfold coordinateWronskian; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [hMulMemAdjoin]; exact hlt
    · rw [hMulMemAdjoin]; exact h01Impl
  have hdiag : ∀ i, w (coordinateWronskian D b i i) < M := fun i => by
    rw [show coordinateWronskian D b i i = 0 by unfold coordinateWronskian; ring, w.map_zero]; exact zero_lt_iff.mpr hM0Impl
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact h01Impl | exact hAddSubgroupBound | exact h12 | exact h23 | exact hPowBound_74 | exact hlt
      | (rw [hMulMemAdjoin]; exact h01Impl) | (rw [hMulMemAdjoin]; exact hAddSubgroupBound) | (rw [hMulMemAdjoin]; exact h12)
      | (rw [hMulMemAdjoin]; exact h23) | (rw [hMulMemAdjoin]; exact hPowBound_74) | (rw [hMulMemAdjoin]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  have := hallImpl q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem mulBoundInProof_372 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (_subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 0 ≤ w 2 * maxWronskianRatio D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hNonnegative_2, hNonnegative, -, -⟩ := nonnegativeInProof_6 D w δ b hs algebraMapInProof_156
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hem : firstPairValuationRatio w b = 1 := by rw [firstPairValuationRatio, hu 0, hu 1, max_self, div_self hn0Impl]
  simp only [hem, one_pow, mul_one] at hNonnegative_2 hNonnegative
  have hP := powIdentity_1097 D w b hs hu h2 hNonnegative_2
  have hE0 : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, maxCoordinateValuation w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at hn0Impl
  rw [hE] at hE0 hNonnegative_2 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0Impl
  have memComplSingletonIff : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have h8Impl : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have hExpEqGcongr : w 4 < 1 := lt_of_le_of_lt h42 h2
  have hPowEqBy_741 : w (coordinateWronskian D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := hNonnegative_2
    rw [pairedWronskianRatio, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show coordinateWronskian D b 3 2 = -coordinateWronskian D b 2 3 by unfold coordinateWronskian; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have coeffInProof_53 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self hn0Impl]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self hn0Impl]
  have hValuationEqOne : D u = coordinateWronskian D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, coordinateWronskian]
    field_simp
  have hDv : D v = coordinateWronskian D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, coordinateWronskian]
    field_simp
  have hDetFinThree_20 : w (D u) = E := by
    rw [hValuationEqOne, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have hMulEqBy_150 : w (D v) ≤ w 2 * E := by
    rw [hDv, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact hPowEqBy_741
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : eighthPowerDifference b = W * b 3 ^ 8 := by
    rw [eighthPowerDifference, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 coeffInProof_53), one_mul]
    linear_combination hs.eq
  have hPolynomialGtAlgebraMap : W ≠ 0 := by
    have h : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have hWBound : w W ≤ w 4 := by
    have h := hNonnegative
    rw [eighthPowerGapRatio, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 hn0Impl)] at h
    exact h
  have hPowEqBy_572 : w (equivPermLam_2 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := algebraMapInProof_156
    unfold DisjointSubgroupEquivCondition maxNonnegative_3 at hd
    have hPowEqOnePow_2 : eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt hNonnegative hExpEqGcongr
    rw [ite_eq_left hPowEqOnePow_2, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have hubImpl : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ coeffInProof_53]
  have hPowIdentity_560 : equivPermLam_2 D δ b = coordinateWronskian D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : eighthPowerDifference b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 coeffInProof_53)]
    rw [equivPermLam_2, hg, ← hu', symbol, lam, hbe, hY', hubImpl]
    field_simp
  have hLamIdentity_11 : w Y ≤ w 2 ^ 2 * E := by
    have h := hPowEqBy_572
    rw [hPowIdentity_560, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero memComplSingletonIff hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero hE0 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have hc4Impl : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, hc4Impl, one_mul, one_mul, one_mul]
    rw [h'] at hWBound
    exact absurd hWBound (not_le.mpr hExpEqGcongr)
  have hPowEqAlgebraMap : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd hWBound (not_le.mpr hlt)
  obtain ⟨-, hAlgebraMapMemO⟩ := hR K F w δ h2 hap
  have hr := hAlgebraMapMemO v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans hWBound h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le hPowEqAlgebraMap hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have hMulBound_36 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have hDW : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have hidImpl : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', hMulBound_36, hDW]; ring
  have hValuationIdentity_7 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← hidImpl, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, h8Impl, w.map_mul, w.map_mul,
      hDetFinThree_20] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le hLamIdentity_11 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 memComplSingletonIff))).mp h'
  obtain ⟨e1, hE1Bound⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, hExpEqBy⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have hMulEqBy_233 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← hubImpl, ← hE1Bound, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ coeffInProof_53]
  have hMulEqBy_201 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← hExpEqBy, hwv, hw 3, one_mul] at h
    exact h
  have hminImpl : deletedCoordinateMinor D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', hE1Bound, hExpEqBy, hValuationEqOne, hDv]
    subst hu' hv'
    unfold deletedCoordinateMinor coordinateWronskian
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have hE2Impl : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have hT2Impl : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, hDetFinThree_20]; exact mul_le_mul' le_rfl hMulEqBy_201
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' hMulEqBy_150 hMulEqBy_233) hE2Impl
  rw [hE]
  unfold scaledMinorValuationRatio scaledDifferentialMinor
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hn0Impl)), hminImpl, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl hValuationIdentity_7
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hT2Impl)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem maxBound_153 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem valuationMapNegEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
  have e : coordinateWronskian D b j i = -coordinateWronskian D b i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem mulEqAdd_90 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    coordinateWronskian D b 3 1 * deletedCoordinateMinor D b c 1 = coordinateWronskian D b 3 0 * deletedCoordinateMinor D b c 0 + coordinateWronskian D b 3 2 * deletedCoordinateMinor D b c 2 ∧
      coordinateWronskian D b 1 3 * deletedCoordinateMinor D b c 3 = coordinateWronskian D b 1 0 * deletedCoordinateMinor D b c 0 + coordinateWronskian D b 1 2 * deletedCoordinateMinor D b c 2 := by
  simp only [coordinateWronskian, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem maxBound_109 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (deletedCoordinateMinor D b (δ ∘ b) k) ≤
      max (w (deletedCoordinateMinor D b (δ ∘ b) i)) (w (deletedCoordinateMinor D b (δ ∘ b) j))) :
    scaledMinorValuationRatio D w δ b k ≤ max (scaledMinorValuationRatio D w δ b i) (scaledMinorValuationRatio D w δ b j) := by
  have key : ∀ l, scaledMinorValuationRatio D w δ b l = w 4 * w (deletedCoordinateMinor D b (δ ∘ b) l) * (maxCoordinateValuation w b ^ 3)⁻¹ := fun l => by
    simp only [scaledMinorValuationRatio, scaledDifferentialMinor, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem maxBound_134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (hnn : pairedWronskianRatio D w b < maxWronskianRatio D w b) :
    scaledMinorValuationRatio D w δ b 1 ≤ max (scaledMinorValuationRatio D w δ b 0) (scaledMinorValuationRatio D w δ b 2) ∧
      scaledMinorValuationRatio D w δ b 3 ≤ max (scaledMinorValuationRatio D w δ b 0) (scaledMinorValuationRatio D w δ b 2) := by
  have hu0 : maxCoordinateValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have hbnImpl : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have equivPerm := valuationMapNegEq_9 D w b
  set s := max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) with hs_defImpl
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with consInProof_35
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
      simp only [maxWronskianRatio, pairedWronskianRatio, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 0 1) (by simp only [coordinateWronskian]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 3 2) (by simp only [coordinateWronskian]; ring)).trans ?_
    rw [equivPerm 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := coordinateWronskian D b 0 3) (Z := coordinateWronskian D b 3 2) (by simp only [coordinateWronskian]; ring)).trans ?_
    rw [equivPerm 2 3]
    exact max_le hAddNeZero_2 (le_max_of_le_right (le_max_right _ _))
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by simp [coordinateWronskian]
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound
      | (rw [equivPerm]; first | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound)
      | (rw [hdiag]; exact zero_le)
  have hSLeMul : S ≤ max (w (coordinateWronskian D b 1 3)) s := Finset.sup_le fun q _ => hallImpl q.1 q.2
  have hPowEqLeSelfPow_10 : S ≤ w (coordinateWronskian D b 1 3) := by
    rcases le_max_iff.mp hSLeMul with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans hPowEqLeSelfPow_10
  have hP0 : w (coordinateWronskian D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le hPowEqLeSelfPow_10).ne'
  obtain ⟨e1, e3Impl⟩ := mulEqAdd_90 D b (δ ∘ b)
  have m1 := maxBound_153 w (by rw [equivPerm]; exact hP0) (by rw [equivPerm 1 3]; exact hle 3 0)
    (by rw [equivPerm 1 3]; exact hle 3 2) e1
  have maxLeMaxRightMap := maxBound_153 w hP0 (hle 1 0) (hle 1 2) e3Impl
  exact ⟨maxBound_109 D w δ b 0 2 1 m1, maxBound_109 D w δ b 0 2 3 maxLeMaxRightMap⟩

theorem pIdentity_67 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (hvImpl : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra hNeInProof
  have hlt : w x < P := lt_of_le_of_ne hx hNeInProof
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, hvImpl, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, hvImpl, hy] at hz
  exact lt_irrefl _ hz

theorem maxIdentity_276 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem powEqEquivPerm_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ h8Impl (by linear_combination hd)
  unfold coordinateWronskian eighthPowerDifference
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem maxIdentity_74 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c
end MaxMaxMaxCommPosbTheory_2
end submoduleInProof_397
end Arithmetic.FourTermEighthPowers
end
end
