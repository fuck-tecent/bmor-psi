import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences3

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M35333 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求秩非负。 -/
def PrimesSubCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ normFinrank a * RLat.rel U U'
/-- 要求A.B.indepCondNorm的上界。 -/
def PrimesSubCond_12 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10
/-- 要求并的上界。 -/
def PrimesSubCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.StepGen U → A.StepGen U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求Nonempty。 -/
def InjectiveSupportMonomialCond : Prop :=
  ∀ (A : SmMask) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.SaturatedFil k R H N z)
/-- 要求A.FamInter。 -/
def LogFinrankLogCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (s : A.psIdl),
      (∀ v, s ≠ N v) →
    A.FamInter (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * localHeight s + 2 * (k * R) * logFinrank_2 A.F +
      logAux_6 2000 k R H) (C.fiber s)
/-- 要求所需的f存在。 -/
def PrimesBelowCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z),
    ∃ (f : A.prodMes → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧ ∀ (P : A.prodMes) (s : A.psIdl),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittField P.1))) → dist (A.reduceFil P (C.fiber s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P
/-- 要求A.D的上界。 -/
def LogCond_7 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.fiber u) ≤ ∑ v, A.D (z v) +
      Real.log u * (radius (C.fiber u).negShift * (∑ v, radius (z v).negShift - radius (C.fiber u).negShift)) +
          (k + 1) * log7 2000 k R H
/-- 要求所需的g存在。 -/
def PrimesLogCond_5 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fiber 0))
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fiber ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
/-- 要求所需的a存在。 -/
def PrimesStepCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
      (q : Nat.Primes) (s u : A.psIdl)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.fiber 0).step a) ((C.fiber s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.fiber 0) + logAux_6 2000 k R H
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
end

/- P.M62652 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
/-- 要求交恒等式。 -/
def PrimesSubCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.realize ℓ (U ⊓ U') =
      A.B.realize ℓ U ⊓ A.B.realize ℓ U'
/-- 要求Nat.Primes等条件同时成立。 -/
def SubSummableCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
    (∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (U ⊔ U')) (A.B.realize ℓ U ⊔ A.B.realize ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ U U'
/-- 要求属于Real.log。 -/
def PrimesSubCond_16 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.StepGen U →
      A.StepGen U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.boundCondPrimesLog q U U'
/-- 要求A.B.relReal2的上界。 -/
def PrimesSubCond_15 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.relReal2 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        RLat.rel U U'
/-- 要求并的上界。 -/
def PrimesSubCond_13 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.StepGen U → A.StepGen U' →
    A.B.relReal2 ℓ a (U ⊔ U') V ≤ A.B.relReal2 ℓ a U V + A.B.relReal2 ℓ a U' V + A.B.locJoinDefect ℓ U U'
/-- 要求交的上界。 -/
def PrimesSubCond_14 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.StepGen U → A.StepGen U' →
    A.B.relReal2 ℓ a V (U ⊓ U') ≤ A.B.relReal2 ℓ a V U + A.B.relReal2 ℓ a V U' + A.B.locJoinDefect ℓ U U'
/-- 要求维数的上界。 -/
def PrimesSubCond_18 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 → A.StepGen U → A.StepGen U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' ≤
      A.B.relReal2 ℓ a U U' + A.B.locJoinDefect ℓ U U'
/-- 要求秩恒等式。 -/
def NumberFieldPrimesCond_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    normFinrank a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    normFinrankPadicValInt q a = ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)
/-- 要求PrimesSubCond_4。 -/
def ArithAllDegreesFormCond_54 : Prop := PrimesSubCond_15 → NumberFieldPrimesCond_4 → PrimesSubCond_4
/-- 要求PrimesSubCond_5。 -/
def ArithAllDegreesFormCond_68 : Prop := PrimesSubCond_13 → PrimesSubCond_14 → PrimesSubCond_18 → NumberFieldPrimesCond_4 → PrimesSubCond_16 →
    PrimesSubCond_5
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由assemble推出PrimesSubCond_4。 -/
theorem assembleAux (assemble : ArithAllDegreesFormCond_54) (le : PrimesSubCond_15) (errCond : NumberFieldPrimesCond_4) :
    PrimesSubCond_4 :=
  assemble le errCond
/-- 由assemble推出PrimesSubCond_5。 -/
theorem assembleSup (assemble : ArithAllDegreesFormCond_68) (matrixMapOne : PrimesSubCond_11) (summable : SubSummableCond)
    (hMap_306 : SubSummableCond → PrimesSubCond_16) (sup : SubSummableCond → PrimesSubCond_13)
    (inf : PrimesSubCond_11 → SubSummableCond → PrimesSubCond_14) (lower : SubSummableCond → PrimesSubCond_18)
    (errCond : NumberFieldPrimesCond_4) :
    PrimesSubCond_5 :=
  assemble (sup summable) (inf matrixMapOne summable) (lower summable) errCond (hMap_306 summable)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 改写后证明PrimesSubCond_11。 -/
theorem matrixMapOne : PrimesSubCond_11 := by
  intro A ℓ U U'
  have h := A.B.realize_inf_comap ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
namespace ArithAllDegreesFormCond_68
/-- 由sum_le_sum推出属于Real.log。 -/
theorem logBound_173 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end ArithAllDegreesFormCond_68
open ArithAllDegreesFormCond_68 in
/-- 由线性关系推出该结论。 -/
theorem supInf : ArithAllDegreesFormCond_68 := by
  intro sup inf lower errCond hMap_306 A q a U U' V ha hU hU'
  classical
  set s := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := hMap_306 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.indepCondNorm q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a W W' :=
      fun W W' => by
    simp only [NumberFieldPrimesPlaceDegData.indepCondNorm, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have primeCond_24 := (errCond A.F q a ha).2
    have key : normFinrankPadicValInt q a * RLat.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      rw [primeCond_24, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
end

/- P.M84510 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
namespace SubSummableCond
/-- 用外延性验证A.B.localReal恒等式。 -/
theorem matEqRel (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (U ⊔ U')) (A.B.realize ℓ U ⊔ A.B.realize ℓ U') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumberFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]
/-- 由A.dg.summable推出A.B.globalReal不等。 -/
theorem primesENNRealDistinct_2 (A : SmMask) {U U' : A.M.Sub Unit} (hU : A.StepGen U) (hU' : A.StepGen U') :
    A.B.globalReal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ :=
  A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules hU hU')
/-- 改写后证明两项不等。 -/
theorem eNNRealOfRealNe {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 改写后证明Summable。 -/
theorem summableGtLog_6 {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
end SubSummableCond
open SubSummableCond in
/-- 化简后证明SubSummableCond。 -/
theorem finSummable : SubSummableCond := by
  intro A U U' hU hU'
  have h := primesENNRealDistinct_2 A hU hU'
  simp only [NumberFieldPrimesPlaceDegData.globalReal, matEqRel] at h
  exact ⟨eNNRealOfRealNe h, summableGtLog_6 h⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由线性关系推出PrimesSubCond_16。 -/
theorem hUInsert (h : SubSummableCond) : PrimesSubCond_16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold NumberFieldPrimesPlaceDegData.boundCondPrimesLog NumberFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF
namespace PrimesSubCond_15
/-- 改写后证明T.rel恒等式。 -/
theorem relEq_58 {T : CSys} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.relE X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.relE Y W,
    sup_comm X W, T.rel9 (le_sup_right : W ≤ Y ⊔ W) X]
end PrimesSubCond_15
/-- 由线性关系推出PrimesSubCond_15。 -/
theorem grpOverMono : PrimesSubCond_15 := by
  intro A ℓ a U U' ha
  have hY : A.B.realize ℓ (U ⊓ U') ≤ A.B.realize ℓ U := (A.B.realize ℓ).mono inf_le_left
  have hY' : A.B.realize ℓ (U ⊓ U') ≤ A.B.realize ℓ U' := (A.B.realize ℓ).mono inf_le_right
  have split := PrimesSubCond_15.relEq_58 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)
  rw [A.B.hADistinct ℓ a U ha, A.B.hADistinct ℓ a _ ha] at split
  have finite : (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U)
      (A.B.realize ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _))] at real
  calc A.B.relReal2 ℓ a U U'
      ≤ ((A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U)
          (A.B.realize ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.natNeEval2 ℓ).T.relBd _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' := by
        rw [RLat.rel, FMS.subCardEq, FMS.subCardEq, mul_sub]
        linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
namespace PrimesSubCond_13
/-- 改写后证明a.toReal的上界。 -/
theorem toRealBound_2 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he
/-- 改写后证明并不等。 -/
theorem relNeTop {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.realize ℓ U) (B.realize ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top
end PrimesSubCond_13
open PrimesSubCond_13 in
/-- 由U'推出PrimesSubCond_13。 -/
theorem hUUnfoldMap : SubSummableCond → PrimesSubCond_13 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold NumberFieldPrimesPlaceDegData.relReal2 NumberFieldPrimesPlaceDegData.locJoinDefect
  exact toRealBound_2 (AddNeTopLeAdd.relBd23 _ _ _ _)
    (relNeTop A.B ℓ ha U V) (relNeTop A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSubCond_14
variable {T : CSys}
/-- 改写后证明交的上界。 -/
theorem relBd14 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBd2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBd7 X Y Y') le_rfl
/-- 改写后证明交的上界。 -/
theorem relBd35 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (val_sup_add_val_inf : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel5 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.relE, T.relE, ← sup_sup_distrib_right, T.relE,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.relE, ← val_sup_add_val_inf, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.relBd3 le W)
  have triA := T.relBd2 B (S ⊔ S') W
  rw [key, add_comm] at triA
  exact (ENNReal.add_le_add_iff_right fin).1 triA
end PrimesSubCond_14
open PrimesSubCond_14 in
/-- 改写后证明PrimesSubCond_14。 -/
theorem hUScalar (hb : PrimesSubCond_11) (h : SubSummableCond) : PrimesSubCond_14 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.hADistinct ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * FMS.rank S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FMS.valNonneg5 S)
  have val_sup_add_val_inf : (A.B.pl ℓ).T.rel (A.B.realize ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.realize ℓ U ⊓ A.B.realize ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.realize ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.realize ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FMS.rankinf]
  have hSubRel : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.realize ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.relBd _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.relBd2 (A.B.realize ℓ V)
      ((A.B.realize ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.realize ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (relBd14 _ _ _) (relBd35 ((A.B.realize ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) val_sup_add_val_inf)))
  rw [← hb A ℓ U U'] at bound
  unfold NumberFieldPrimesPlaceDegData.relReal2 NumberFieldPrimesPlaceDegData.locJoinDefect
  rw [← ENNReal.toReal_add (hSubRel _ _) (hSubRel _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm
namespace PrimesSubCond_18
/-- 改写后证明T.rel恒等式。 -/
private theorem relEq_58 {T : CSys} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.relE B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.relE, sup_comm B,
    T.rel9 le_sup_right]
/-- 改写后证明乘积的上界。 -/
private theorem eNNRealLeRel_3 {T : CSys} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relEq_58 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using AddNeTopLeAdd.relBd23 B S S' (S' ⊔ W)
end PrimesSubCond_18
open PrimesSubCond_18 in
/-- 改写后证明PrimesSubCond_18。 -/
theorem hUMatrix (h : SubSummableCond) : PrimesSubCond_18 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.realize ℓ U' ≤ A.B.realize ℓ (U ⊔ U') := (A.B.realize ℓ).monotone le_sup_right
  have hGrpOverEq_13 : A.B.realize ℓ U ≤ A.B.realize ℓ (U ⊔ U') := (A.B.realize ℓ).monotone le_sup_left
  have key := eNNRealLeRel_3 (S := A.B.realize ℓ U) le hc (FMS.valNonneg5 U')
      (A.B.hADistinct ℓ a (U ⊔ U') ha)
    (A.B.hADistinct ℓ a U' ha)
  have hRelNeHU : T.rel (A.B.realize ℓ (U ⊔ U')) (A.B.realize ℓ U ⊔ A.B.realize ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelDistinct : T.rel (A.B.realize ℓ U) (A.B.realize ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.relBd3 hGrpOverEq_13 _).trans (T.relBd _ le_sup_right))
    exact (A.B.hADistinct ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelDistinct, hRelNeHU⟩),
    ENNReal.toReal_add hRelDistinct hRelNeHU] at key
  rw [RLat.relEqSub2, FMS.subCardEq, FMS.subCardEq]
  exact key
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm
namespace NumberFieldPrimesCond_4
/-- 改写后证明对数恒等式。 -/
theorem logEqIndepCond (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 n, Real.log ℓ * (multiplicity (ℓ : ℕ) n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (multiplicity p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]
/-- 由定义得padicValInt恒等式。 -/
theorem padicValIntEqPadicValNat (p : ℕ) (z : ℤ) : padicValInt p z = multiplicity p z.natAbs := rfl
/-- 化简后证明intHt恒等式。 -/
theorem logEq_17 {z : ℤ} (hz : z ≠ 0) : intHt z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [intHt, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]
end NumberFieldPrimesCond_4
open NumberFieldPrimesCond_4 in
/-- 分情形证明该结论。 -/
theorem logIdeal_2 : NumberFieldPrimesCond_4 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have diffExp : normFinrank a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [normFinrank, logEq_17 hz, logEqIndepCond, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValIntEqPadicValNat, mul_div_assoc]
  refine ⟨diffExp, ?_⟩
  rw [normFinrankPadicValInt, diffExp]
  by_cases hq : q ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hvAux : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValIntEqPadicValNat]
      refine multiplicity_eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hvAux]
    simp
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Arithmetic.AllDegreesForm.ColumnAxioms
namespace ArithAllDegreesFormCond_54
/-- 由mul_nonneg推出对数非负。 -/
theorem logNonneg5 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
end ArithAllDegreesFormCond_54
open ArithAllDegreesFormCond_54 in
/-- 逐步推得该结论。 -/
theorem relRelNonneg : ArithAllDegreesFormCond_54 := by
  intro le errCond A q a U U' ha
  have hsum := (errCond A.F q a ha).1
  have hrel : 0 ≤ RLat.rel U U' := RLat.relNonneg U U'
  refine ⟨?_, ?_⟩
  · unfold NumberFieldPrimesPlaceDegData.indepCondNorm
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold NumberFieldPrimesPlaceDegData.indepCondNorm
    calc _ ≤ ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                RLat.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (logNonneg5 ℓ a) hrel)
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end
end

/- P.M05817 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F)
/-- 改写后证明并不等。 -/
private theorem relNeTop (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.realize ℓ U) (B.realize ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top
/-- 改写后证明B.relReal2的上界。 -/
private theorem addBound_429 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' hGt_10 : B.M.Sub Unit) :
    B.relReal2 ℓ a U hGt_10 ≤ B.relReal2 ℓ a U U' + B.relReal2 ℓ a U' hGt_10 := by
  unfold NumberFieldPrimesPlaceDegData.relReal2
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.realize ℓ U' ⊔ o) (B.realize ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.realize ℓ U') (B.realize ℓ hGt_10 ⊔ o) := by
    have h := RelEdist.relLeReal (B.pl ℓ).T.toMSys (B.realize ℓ U') (B.realize ℓ hGt_10 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.realize ℓ U) (B.realize ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.realize ℓ U) (B.realize ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.realize ℓ U') (B.realize ℓ hGt_10 ⊔ o) :=
    (RelEdist.relBd2 _ _ (B.realize ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (relNeTop B ℓ ha U U')
      (relNeTop B ℓ ha U' hGt_10)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨relNeTop B ℓ ha U U', relNeTop B ℓ ha U' hGt_10⟩) hle
/-- 改写后证明PrimesSubCond_12。 -/
theorem unfoldSumAddDistrib : PrimesSubCond_12 := by
  intro A q a U U' hGt_10 ha
  unfold NumberFieldPrimesPlaceDegData.indepCondNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (addBound_429 A.B ℓ ha U U' hGt_10) (Real.log_natCast_nonneg _)
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M11948 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由assembleAux推出PrimesSubCond_4。 -/
theorem constantFamilyComparisonConstant_4 : PrimesSubCond_4 :=
  assembleAux relRelNonneg grpOverMono logIdeal_2
/-- 由assembleSup推出PrimesSubCond_5。 -/
theorem assembleSupFinSummable : PrimesSubCond_5 :=
  assembleSup supInf matrixMapOne finSummable hUInsert hUUnfoldMap hUScalar hUMatrix
      logIdeal_2
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end

/- P.M29951 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 以求和定义rangeToReal。 -/
def rangeToReal (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求A.D恒等式。 -/
def IocStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), A.IsFinGenerated y → BinFm.IntStep y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i)
/-- 要求对数的上界。 -/
def LogDegCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
    ∑ v, -A.D (E.z v) - 300 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)
/-- 要求和式的上界。 -/
def SubDegCond_4 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg S + A.B.globalDefect (PadicPure.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 e))) +
        A.dg.deg (S.map (matZ A.F (PadicPure.ev 0 e))) + 2 * lamBinEnt (e + 1)
/-- 要求A.dg.deg的上界。 -/
def SubDegCond_5 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (PadicPure.renameLeAdd e))) ≤ A.dg.deg S + 2 * lamBinEnt (2 * e + 1)
/-- 要求属于A.B.localReal。 -/
def PrimesToRealCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1)) + A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEnt (2 * e + 2)
/-- 要求属于rangeToReal。 -/
def PrimesLogCond_4 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.rHBd (0, 1)) + 400 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubDegCond_5
universe u
/-- 逐点定义mvPolyAux_275。 -/
def mvPolyAux_275 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_547 (F : Type) [Field F] (e : ℕ) :
    reindexMat F (mvPolyAux_275 e) * matZ F (inclRightMat (Fin 1) (Fin e)) = matZ F (PadicPure.renameLeAdd e) := by
  ext k j
  simp [Matrix.mul_apply, reindexMat, inclRightMat, BinFm.linMat, mvPolyAux_275]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_69 (F : Type) [Field F] (e : ℕ) :
    (matZ F (inclRightMat (Fin 1) (Fin e))).transpose * matZ F (inclRightMat (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply, eq_comm]
/-- 逐步推得A.map恒等式。 -/
theorem comapSubmEqA_4 {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).comap t = A := by
  rw [SMS.Sub.algEqI]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [SMS.Sub.hIdL, h, SMS.Sub.matEqS]
    _ ≤ (⊥ : M.Sub κ).map s := SMS.Sub.monoE s ((SMS.Sub.galConnectionSub2 t).l_u_le ⊥)
    _ = ⊥ := SMS.Sub.subEqBot2 s
/-- 由多项式不等式推出对数的上界。 -/
theorem cardLeAdd_14 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * lamBinEnt (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, lamBinEnt]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith
end SubDegCond_5
open SubDegCond_5 in
/-- 由线性关系推出SubDegCond_5。 -/
theorem matrixSubmSystem : SubDegCond_5 := by
  intro A e S hS
  have hY : A.B.toGsGeo.StepGen (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) := SMS.GeneratedBy.map _ hS
  have hX : S.map (matZ A.F (PadicPure.renameLeAdd e)) =
      (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))).map (reindexMat A.F (mvPolyAux_275 e)) := by
    rw [SMS.Sub.hIdL, matrixEq_547]
  have cut := A.dg.cut _ hY
  rw [comapSubmEqA_4 (matrixEqOne_69 A.F e)] at cut
  have left := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (projLeftMat (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.globalDefect (projLeftMat (Fin 1) (Fin e)) (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := cardLeAdd_14 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesToRealCond
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_525 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.ev 0 e) =
    monomialRow ((0 : F), 1) e := by
  ext k i
  simp [monomialRow]
/-- 用外延性验证matZ恒等式。 -/
theorem mat388 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.renameLeAdd e) = linMat (1 : F) 0 e := by
  ext i j
  simp [linMat]
/-- 改写后证明交恒等式。 -/
theorem subEq_115 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    E.sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 (e + 1))) =
      (E.sections e).map (matZ A.F (PadicPure.renameLeAdd e)) := by
  have off : E.saMvP (0, -1) := ⟨by simp, fun v => by simpa [Data.degNeEval] using h₀.2 v⟩
  rw [matrixEq_525, mat388, smsSub2 (by simp), neg_zero, ← E.comapSmId5 off e,
      SMS.Sub.comapEqSub,
    inf_comm]
/-- 由整数约束推出和式恒等式。 -/
theorem addEqStepAux_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    (E.sections (e + 1)).map (matZ A.F (PadicPure.ev 0 (e + 1))) =
        (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - e) = e + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.sumR : ℝ) - e⌉ = (E.sumR : ℤ) - e := by
      rw [show (E.sumR : ℝ) - e = (((E.sumR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe h₀, hidx, matrixEq_525]
end PrimesToRealCond
open PrimesToRealCond in
/-- 由线性关系推出PrimesToRealCond。 -/
theorem partToReal : ∀ (_ : SubDegCond_4) (_ : SubDegCond_5), PrimesToRealCond := by
  intro hconstAux_2 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.globalDefect (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PadicPure.ev 0 (e + 1)) _
        (finAux_5 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hconstAux_2 A _ (finAux_5 A E (e + 1))
  have h₂ := hMul A _ (finAux_5 A E e)
  rw [subEq_115 A E h₀, addEqStepAux_2 A E h₀] at h₁
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  unfold SmMask.idlEqP
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesLogCond_4
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 由E.submSys2推出A.B.StepGen。 -/
theorem finAux_5 (e : ℕ) : A.B.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明A.IsFinGenerated。 -/
theorem imSubset (h₀ : E.saMvP (0, 1)) : A.IsFinGenerated (E.rHBd (0, 1)) := by
  rw [← E.stepVarEq h₀]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ h₀.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1
/-- 由E.stepVarEq推出BinFm.IntStep。 -/
theorem oneInfty (h₀ : E.saMvP (0, 1)) : BinFm.IntStep (E.rHBd (0, 1)) E.sumR :=
  E.stepVarEq h₀ ▸ E.oneInfty h₀.1
/-- 用反证法证明E.H至少为一。 -/
theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    have : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v
/-- 由线性关系推出乘积的上界。 -/
theorem logBd9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEnt (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHAux : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHAux
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEnt]
  push_cast at this ⊢
  linarith
/-- 由整数约束推出属于Finset.range。 -/
theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl
end PrimesLogCond_4
open PrimesLogCond_4 in
/-- 由多项式不等式推出PrimesLogCond_4。 -/
theorem imageSubsetLhs (stepsAux : PrimesToRealCond) (midAux_2 : LogDegCond_2) (hclosedAux : IocStepCond) :
    PrimesLogCond_4 := by
  intro A k E h₀ s
  have hD := hclosedAux A _ E.sumR (imSubset E h₀) (oneInfty E h₀)
  have lhs : ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ := by
    simp only [rangeToReal, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : A.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) + A.idlEqP
              ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := stepsAux A E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) :=
          monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) =
        A.dg.deg (E.sections 0) - A.dg.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) =
        -A.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := midAux_2 A E (2 * E.sumR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (finAux_5 E 0)
    have hH := oneBd4 E hR
    have powLeAdd := logBd9 hR hH
    have diffExp : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := mul_nonneg (by positivity) diffExp
    nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求乘积的上界。 -/
def PrimesSupportMonomialCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.saturatedHull e).matUnder 1 z R - z.mom1 * E.matZMod e) -
        2 * R * (A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e)).toReal ≤
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e)))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
/-- 要求和式的上界。 -/
def PrimesSupportMonomialCond_7 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R →
    padicValInt ℓ u * ((E.h A.mass).matUnder 1 z R - z.mom1 * ∑ v, (E.z v).mom1) - 2 * R *
        rangeToReal A E ℓ ≤
      (A.natNeEval2 ℓ).b (E.rHBd ((u : A.F), 1)) ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 要求和式的上界。 -/
def SupportMonomialStepCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.F) (j : ℕ), 2 ≤ k → E.saMvP (s, 1) →
    E.sections (j + 1) ≤ (BinFm.piSp fun i : Fin (j + 1) =>
      (E.rHBd (s, 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)).map (BinFm.symMat !![1, -s; 0, 1] (j + 1))
/-- 要求并的上界。 -/
def PrimesRelCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (s u : A.psIdl) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.saMvP (0, 1) → E.saMvP ((s : A.F), 1) →
    (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
      (A.B.realize ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o) ≤
      A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end

/- P.M13222 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SupportMonomialCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (s : A.psIdl),
      (∀ v, s ≠ N v) →
    A.IsFinGenerated (C.fiber s) ∧ BinFm.IntStep (C.fiber s) (k * R)
/-- 要求A.D恒等式。 -/
def RangeMatrixCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : A.F × A.F), E.saMvP p →
    A.D (E.rHBd p) = -∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M63122 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由E.exIsFac构造toAffinePoint_18。 -/
def toAffinePoint_18 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.exIsFac v 0 0 * p.1 + E.exIsFac v 0 1 * p.2
/-- 由A.dg.deg构造addLeCard。 -/
def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matZ A.F t)) +
    A.B.globalDefect t S
/-- 要求和式的上界。 -/
def IsCoprimeSupportMonomialCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.saMvP ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.sumR →
    addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤
      j * ht p * FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) + 3 * lamBinEnt
          (4 * E.sumR + 1)
/-- 要求A.dg.deg的上界。 -/
def SubIsCoprimeCond : Prop :=
  ∀ (A : SmMask) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (BinFm.linMat p.2 (-p.1) e))) ≤
        A.dg.deg S - FMS.rank S * ht p + 2 * lamBinEnt (2 * e + 1)
/-- 要求秩的上界。 -/
def PrimesPadicValIntCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FMS.rank ((E.sections e).map (matZ A.F (BinFm.monomialRow p e))) -
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (BinFm.monomialRow p e)))
        ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.localReal ℓ (BinFm.monomialRow p e) (E.sections e)).toReal
/-- 要求属于Real.log。 -/
def PrimesIsCoprimeCond_3 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j) + FMS.rank (E.sections j) * ht p - 2 * lamBinEnt (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
          FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ
            ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤
      A.idlEqP ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
/-- 要求属于padicValInt。 -/
def PrimesIsCoprimeCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (2 * E.sumR)) + ht p * (radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.rHBd ((p.1 : A.F), (p.2 : A.F))).mom1) *
          ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ -
        200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b (E.rHBd ((p.1 : A.F), (p.2 : A.F)))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.rHBd ((p.1 : A.F), (p.2 : A.F)))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end

/- P.M08332 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesSupportMonomialCond
open SMS SMS.Sub ClA BinFm PadicPure
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用外延性验证A.B.realize的上界。 -/
theorem map_realize_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.realize ℓ S).map t ≤ A.B.realize ℓ (S.map (matZ A.F t)) := by
  have h := A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S
  rwa [A.B.matrixAux_101, show mvPolyFractionRing (matZ (𝓞 A.F) t) =
      matZ A.F t by ext k i; simp [mvPolyFractionRing, matZ]] at h
/-- 改写后证明A.B.realize恒等式。 -/
theorem subE2 : A.B.realize ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.mass, mul_one])
/-- 用归纳法证明A.B.realize恒等式。 -/
theorem grpEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.realize ℓ (s.inf fun j => (S j).comap (matZ A.F (t j))) =
      (A.natNeEval2 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.realize ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subE2 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.realize_inf_comap, ih, inf_assoc,
        inf_comm (s.inf _)]
open Classical in
/-- 改写后证明A.B.realize恒等式。 -/
theorem grpEqUniv (U : ι → A.M.Sub Unit) : A.B.realize ℓ (BinFm.piSp U) =
    Finset.univ.inf fun j => (A.B.realize ℓ (U j)).comap fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := grpEqInf A ℓ Finset.univ (fun j : ι => mat76 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matZ A.F (mat76 ℤ fun _ : Unit => j) = mat76 A.F fun _ : Unit => j from
    fun j => matE112 (Int.castRingHom A.F) _] at h
  rw [show BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => evalSm3.2 fun j => ?_
  have := (A.B.isPurerank ℓ (U j)).1.2.1 (comapSmIff4.1
      (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nId] at this
/-- 改写后证明A.B.localReal不等。 -/
theorem matNe {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) :
    A.B.localReal ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 用外延性验证matZ恒等式。 -/
theorem mat116 (u : ℤ) (e : ℕ) : matZ A.F (ev u e) = monomialRow ((u : A.F), 1) e := by
  ext k i
  simp [monomialRow]
/-- 用外延性验证matZ恒等式。 -/
theorem shift3 (n : ℕ) : matZ A.F (shift n) = polyMat X n n := by
  ext r i
  simp [add216]
/-- 用外延性验证matZ恒等式。 -/
theorem trunc2 (n e : ℕ) : matZ A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]
variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu
/-- 改写后证明并的上界。 -/
theorem relBd16 (Γ : A.M.Sub (Fin e))
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e)))) (n : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (Γ.map (matZ A.F (ev u e)))) ((A.B.realize ℓ Γ).map (ev u e) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.realize ℓ (Γ.map (matZ A.F (ev u e))))) ≤
      n * A.B.localReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.isPurerank ℓ Γ).1
  refine (relBd18 (A.B.isPurerank ℓ _).1.1 ((A.natNeEval2 ℓ).T.map_mem_C _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel28 (A.B.isPurerank ℓ _).1 (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev 0 e)))).1
    (by rw [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, hlg]) (map_realize_le A ℓ _ Γ) (map_realize_le A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicBd (A.B.map_smul_eq_scale_padicValInt ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicBd (A.B.map_smul_eq_scale_padicValInt ℓ) hu
          (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.natNeEval2 ℓ).T.relBd _ le_sup_left
/-- 改写后证明A.B.realize的上界。 -/
theorem grpBd {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H) :
    (A.B.realize ℓ Γ).map (ev u e) ≤ (A.B.realize ℓ H).map (ev u n) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) := by
  rw [← padicInt2]
  refine (padicBd (A.B.map_smul_eq_scale_padicValInt ℓ) (pow_ne_zero n hu) (powDvdTrunc u n)
    (A.B.isPurerank ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.hIdL]
  exact monoE _ ((map_realize_le A ℓ _ Γ).trans ((A.B.realize ℓ).mono hJA))
variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.natNeEval2 ℓ).T.Sub Unit}
  (hRHId2 : ∀ i : ℕ, (A.natNeEval2 ℓ).T.scale (i * padicValInt ℓ u) (A.B.realize ℓ (U i)) ≤ 𝔫)
include mono top hRHId2
/-- 逐点验证秩的上界。 -/
theorem relLeReal3 {H : A.M.Sub (Fin n)} (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel ((A.B.realize ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSp fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, subEqTop, inf_top_eq]
  have low : (A.natNeEval2 ℓ).T.scale (padicValInt ℓ (u ^ n)) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicInt2, ← subE2 A ℓ, ← top]
    exact hRHId2 n
  have h := relLeReal4 (H := fun i => A.B.realize ℓ (F i)) (Z := 𝔫.comap (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.isPurerank ℓ _).1)
    (fun i => (A.B.realize ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, last, ← MSys.rel6] at h
  · refine ((A.B.realize ℓ).mono inf_le_right).trans (comapSmIff.1 ?_)
    rw [grpEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [dep2, A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu), padicInt2]
    exact hRHId2 j
  · have pure := (A.B.isPurerank ℓ (F (i + 1))).1
    rw [← A.B.map_smul_eq_scale_padicValInt ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBd21 _ _ _).trans (sup_le_sup ((map_realize_le A ℓ _ _).trans ((A.B.realize ℓ).mono ?_))
        (comapSmIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shift3]
      exact addBd108 U n i
    · rw [Sub.hIdL]
      refine (padicBd (A.B.map_smul_eq_scale_padicValInt ℓ) (pow_ne_zero n hu) (powDvdMat u) pure.2.1).trans ?_
      rwa [matEqBot, bot_sup_eq]
/-- 改写后证明秩的上界。 -/
theorem relOver7 {Γ : A.M.Sub (Fin e)}
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ (Γ.map (matZ A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      n * A.B.localReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  have low : (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← subE2 A ℓ, ← top]
    exact hRHId2 n
  have pure := (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev u e)))).1
  have mid : (A.B.realize ℓ Γ).map (ev u e) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.realize ℓ (Γ.map (matZ A.F (ev u e)))) ≤
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ⊔ (A.B.realize ℓ H).map (ev u n) :=
    sup_le ((grpBd hu hJA).trans_eq (sup_comm _ _))
      (((CSys.monotoneA _ pure.1 CSys.hSSIdMem).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.natNeEval2 ℓ).T.relBd3 mid 𝔫
  rw [MSys.rel9 _ low] at h₂
  refine (add_le_add (((A.natNeEval2 ℓ).T.relBd2 _ _ 𝔫).trans
    (add_le_add (relBd16 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeReal3 hu mono top hRHId2 hN)
omit hu mono top hRHId2
variable {k : ℕ} (E : A.B.SuppDeg k)
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finA (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明E.sections的上界。 -/
theorem truncBd2 (e n : ℕ) : (E.sections e).map (matZ A.F (trunc ℤ n e)) ≤ (E.saturatedHull e).suppIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matEqOne3, comapIffVal4, trunc2]
  exact monoE _ (E.leMonotoneLe le_rfl)
/-- 改写后证明秩恒等式。 -/
theorem matMod5 {u : ℤ} (h : E.saMvP ((u : A.F), 1)) (e : ℕ) :
    FMS.rank ((E.sections e).map (matZ A.F (ev u e))) = E.matZMod e := by
  rw [mat116]
  exact E.matMod5 h e
end PrimesSupportMonomialCond
open PrimesSupportMonomialCond PadicPure BinFm in
/-- 由线性关系推出该结论。 -/
theorem finDet : PrimesSupportMonomialCond := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := PrimesSupportMonomialCond.relOver7 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.natNeEval2 ℓ).T.scale (R * (padicValInt ℓ u : ℝ≥0))
        ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.realize_eq_pl]; exact grpLeMul (A.natNeEval2 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [PrimesSupportMonomialCond.matMod5 E hoff,
                             PrimesSupportMonomialCond.matMod5 E (by exact_mod_cast h₀)])
    (PrimesSupportMonomialCond.truncBd2 E e _)
    (by rw [PrimesSupportMonomialCond.shift3]; exact (E.saturatedHull e).chartMatLe det _ _)
  have hMatrixDistinctEq := PrimesSupportMonomialCond.matNe A ℓ (A.dg.summable (ev 0 e) _ (PrimesSupportMonomialCond.finA E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FMS.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S)
  have gram3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hMatrixDistinctEq,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FMS.rank ((E.saturatedHull e).suppIdeal 1 (2 * R)))⟩
  have keyA := ENNReal.toReal_mono gram3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gram3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gram3).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SatF.mul17 _ det,
    E.isSaturatedEqMod] at keyA
  have low := relBd21 (A.natNeEval2 ℓ) (A.B.isPurerank ℓ ((E.sections e).map (matZ A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.isPurerank ℓ _).2, PrimesSupportMonomialCond.matMod5 E hoff] at low
  rw [SatF.matUnder, mulEqPr, E.isSaturatedEqMod, NumberFieldPrimesPlaceDegData.grpPrimes]
  push_cast at keyA low
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesIsCoprimeCond_3
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_797 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matZ F (monomialRow p e) = monomialRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [monomialRow, matZ]
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_831 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matZ F (linMat α β e) = linMat (α : F) (β : F) e := by
  ext i j
  simp [linMat, matZ]
/-- 改写后证明交恒等式。 -/
theorem submSystemEq_35 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.sections (j + 1) ⊓ SMS.Sub.comap (matZ A.F (monomialRow p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.sections j).map (matZ A.F (linMat p.2 (-p.1) j)) := by
  have off : E.saMvP (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hvAux := hp.2 v
      simp only [Data.degNeEval] at h hvAux
      exact hvAux (by linear_combination -h)
  rw [matrixEq_797, smsSub2 hp.1, matrixEq_831, Int.cast_neg, ← E.comapSmId5 off j,
    SMS.Sub.comapEqSub, inf_comm]
/-- 由整数约束推出和式恒等式。 -/
theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) =
      (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx, matrixEq_797]
/-- 化简后证明属于Real.log。 -/
theorem logBound_338 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ t S).toReal ≤ A.B.globalDefect t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
end PrimesIsCoprimeCond_3
open PrimesIsCoprimeCond_3 in
/-- 由线性关系推出该结论。 -/
theorem divFin : ∀ (_ : SubIsCoprimeCond) (_ : PrimesPadicValIntCond), PrimesIsCoprimeCond_3 := by
  intro hDiv htraceAux A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.sections j) hc (finAux_5 A E j)
  have tau := logBound_338 A (monomialRow p (j + 1)) (finAux_5 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (htraceAux A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [addEqStepAux A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold addLeCard SmMask.idlEqP
  rw [submSystemEq_35 A E hp, addEqStepAux A E hp]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end

/- P.M72714 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesPadicValIntCond
open SMS SMS.Sub CSys BinFm APF.IsCoprimeInt
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.B.realize恒等式。 -/
theorem subEqBot : A.B.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 改写后证明A.B.realize恒等式。 -/
theorem grpOverEq_8 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.realize ℓ (S.map (matZ A.F t)) = (A.B.realize ℓ S).map t := by
  refine le_antisymm ?_ (PrimesSupportMonomialCond.map_realize_le A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matZ A.F (a * b) = matZ A.F a * matZ A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matZ A.F s * matZ A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    rw [← mul,
      ← show matZ A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [comapSm13 h', comapSm13 h, A.B.realize_inf_comap, e, ← top_inf_eq (SMS.Sub.comap _ ⊥), A.B.realize_inf_comap,
      subEqBot]
  exact inf_le_inf_right _ inf_le_right
/-- 整理多项式得乘积的上界。 -/
theorem grpLeMul2 {z : A.M.F} (hz : A.IsFinGenerated z) (q : ℕ) (R j : ℝ) :
    (A.natNeEval2 ℓ).T.scale (j * q) (A.B.realize ℓ (z.step (R - j))) ≤
      (A.natNeEval2 ℓ).T.scale (R * q) ((A.natNeEval2 ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2F.stepEqBot]
    · rw [L2F.stepBd (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.realize ℓ S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => (A.B.isPurerank ℓ S).1.1
  have lub := ((A.natNeEval2 ℓ).isLUB_realizeFilt _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, singleEqMul _ _ (mem _),
    monotoneA _ ((A.natNeEval2 ℓ).T.scaleC _ _ (mem _)) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneA _ (mem _) (mem _)).2 ((A.B.realize ℓ).mono step)) ?_
  rwa [A.B.realize_eq_pl]
/-- 改写后证明差的上界。 -/
theorem grpLeInt {z : A.M.F} (hz : A.IsFinGenerated z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.realize ℓ (piSp fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.natNeEval2 ℓ).T.scale (R * padicValInt ℓ u) ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arActMem (i := ()) fun j => mulMem7 (a := u ^ (j : ℕ)) (grpLeMul2 A ℓ hz _ R j ?_) _
  rw [PrimesSupportMonomialCond.grpEqUniv] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.realize ℓ (z.step (R - j))).1 :=
    comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, Nat.multiplicity_pow, Nat.cast_mul]
  rw [val, ← A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matMem9 coord _
variable {A} {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
/-- 改写后证明toAffinePoint_18非零。 -/
theorem valueNeZero_141 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    toAffinePoint_18 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((toAffinePoint_18 E v p : ℤ) : A.F) = E.degNeEval v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [toAffinePoint_18, BinFm.Data.degNeEval, E.cast, matZ]
    rw [← cast, h, Int.cast_zero])
/-- 改写后证明A.B.realize的上界。 -/
theorem grpLeInt2 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.realize ℓ (E.sections e)).map (monomialRow p e) ≤ (A.natNeEval2 ℓ).T.scale (E.R v * padicValInt ℓ (toAffinePoint_18 E v p))
      ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.sections e ≤
      (piSp fun j : Fin e => (E.z v).step (E.R v - j)).map (matZ A.F (symMat (E.exIsFac v) e)) := by
    rw [show matZ A.F (symMat (E.exIsFac v) e) = symMat (matZ A.F (E.exIsFac v)) e from
      mat35 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (monoE _ ((A.B.realize ℓ).mono le)).trans ?_
  rw [grpOverEq_8 A ℓ (adjugateEqOne (E.one v) e), hIdL, mat38]
  exact grpLeInt A ℓ (E.fin v) (valueNeZero_141 E hp v) _ _ e
variable (A)
/-- 由线性关系推出秩的上界。 -/
theorem padicLeCols {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.realize ℓ S).map t ≤ (A.natNeEval2 ℓ).T.scale ϑ n.pt.1) :
    ϑ * FMS.rank (S.map (matZ A.F t)) - A.B.grpPrimes ℓ (S.map (matZ A.F t)) n ≤
        (A.B.localReal ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.isPurerank ℓ (S.map (matZ A.F t))
  have low := comapNeBd (φ := 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SMS.Sub.nId _).symm)
    (by rw [neg_zero, sId pure.1]; exact PrimesSupportMonomialCond.map_realize_le A ℓ t S)
    (PrimesSupportMonomialCond.matNe A ℓ (A.dg.summable t S hS))
  have shift := add30 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, comapNe, (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (PrimesSupportMonomialCond.map_realize_le A ℓ t S), ENNReal.toReal_zero] at low
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, NumberFieldPrimesPlaceDegData.localReal]
  linarith
end PrimesPadicValIntCond
open SMS SMS.Sub CSys PrimesPadicValIntCond in
/-- 整理多项式得该结论。 -/
theorem finTransEq : PrimesPadicValIntCond := by
  intro A k E ℓ p v e hp
  refine padicLeCols A ℓ (PrimesSupportMonomialCond.finA E e) ((grpLeInt2 ℓ E hp v e).trans_eq ?_)
  rw [GeoPlace.negNegStepEq, ← singleEqMul _ _ ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2), L2F.mul2,
      NNReal.coe_natCast]
  congr 1
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end

/- P.M13400 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace SupportMonomialCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 改写后证明C.E.saMvP。 -/
theorem exMvPEval (C : A.SaturatedFil k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 改写后证明A.IsFinGenerated。 -/
theorem fin (C : A.SaturatedFil k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : A.IsFinGenerated (C.fiber s) := by
  have hp := exMvPEval C hs
  rw [SmMask.SaturatedFil.fiber, ← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1
/-- 改写后证明BinFm.IntStep。 -/
theorem mulGeVal (C : A.SaturatedFil k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) :
    BinFm.IntStep (C.fiber s) (k * R) := by
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  rw [SmMask.SaturatedFil.fiber, ← C.E.stepVarEq hp, ← hR]
  exact C.E.oneInfty hp.1
end SupportMonomialCond_3
/-- 由hs推出该结论。 -/
theorem finAux_10 : SupportMonomialCond_3 := fun _ _ _ _ _ _ C _ hs =>
    ⟨SupportMonomialCond_3.fin C hs, SupportMonomialCond_3.mulGeVal C hs⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M59118 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesIsCoprimeCond_2
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明A.IsFinGenerated。 -/
theorem imSubset {q : A.F × A.F} (hq : E.saMvP q) : A.IsFinGenerated (E.rHBd q) := by
  rw [← E.stepVarEq hq]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ hq.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1
/-- 由E.stepVarEq推出BinFm.IntStep。 -/
theorem oneInfty {q : A.F × A.F} (hq : E.saMvP q) : BinFm.IntStep (E.rHBd q) E.sumR :=
  E.stepVarEq hq ▸ E.oneInfty hq.1
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subE2, top]
  exact mul_eq_zero_of_right _ hn
/-- 改写后证明A.natNeEval2恒等式。 -/
theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) {n : A.X ℓ}
    (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  have hy' := suppMonomialIff.2 hy
  have integral : (A.natNeEval2 ℓ).b y n = ∫ c, A.B.grpPrimes ℓ (y.step c) n := by
    simp only [(A.natNeEval2 ℓ).grpOver2 y (hy'.finFldRange one_pos) n hn, NumberFieldPrimesPlaceDegData.grpPrimes,
        A.B.realize_eq_pl]
  rw [integral, hy'.stepEqIoc one_pos (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 ℓ n) (subEqZero4 ℓ hn)
      (mul_one _).ge]
  simp
/-- 由整数约束推出属于Finset.Ioc。 -/
theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp
/-- 改写后证明属于Finset.range。 -/
theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step (R - j)) = R + y.mom1 := by
  rw [← hy.addEqRange, A.mass, mul_one, add_comm]
/-- 用归纳法证明属于Finset.range。 -/
theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 整理多项式得属于Finset.range。 -/
theorem rangeEqPow {q : A.F × A.F} (hq : E.saMvP q) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E.sections j) - j * FMS.rank ((E.rHBd q).step (E.sumR - j))) =
      radius (E.rHBd q) ^ 2 - E.sumR ^ 2 := by
  simp only [E.range12 hq.1, E.stepVarEq hq]
  rw [(oneInfty E hq).powEqRk, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      range26,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
/-- 由多项式不等式推出乘积的上界。 -/
theorem logBd9 (R : ℕ) : (2 * R : ℕ) * (5 * lamBinEnt (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [lamBinEnt, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith
end PrimesIsCoprimeCond_2
open PrimesIsCoprimeCond_2 in
/-- 由线性关系推出该结论。 -/
theorem intFin (stepsAux : PrimesIsCoprimeCond_3) (comonAux : IsCoprimeSupportMonomialCond) (hclosedAux : IocStepCond) :
    PrimesIsCoprimeCond_2 := by
  intro A k E p 𝔓 hc hp hd
  have int := oneInfty E hp
  have fin := imSubset E hp
  have hSteps := rangeEqPow E hp
  have gam := A.dg.nonpos _ (finAux_5 E 0)
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ (y.step ((E.sumR : ℝ) - j))
    ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j)) +
      ht p * (FMS.rank (E.sections j) - j * FMS.rank (y.step ((E.sumR : ℝ) - j))) + FMS.rank
          (y.step ((E.sumR : ℝ) - j)) * L -
      5 * lamBinEnt (4 * E.sumR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.sumR),
          (b j + A.idlEqP (y.step ((E.sumR : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [stepsAux A E p 𝔓 j hc hp hd, comonAux A E p j hc hp hj,
        monotone4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have expIdentityMemSubalgebra : ∑ j ∈ Finset.range (2 * E.sumR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y
      ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [ioc3 ℓ int ((A.natNeEval2 ℓ).intgIdL _ 0).2.1, ← Finset.mul_sum,
      iocEqRange2 _ fun a => A.B.grpPrimes ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP (y.step ((E.sumR : ℝ) - j)) = -A.D y := by
    rw [hclosedAux A y E.sumR fin int, neg_neg, iocEqRange2 _ fun a => A.idlEqP (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEnt _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.sections j), hSteps, rangeEqAdd int, expIdentityMemSubalgebra, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [logBd9 E.sumR]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end

/- P.M79913 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF Arithmetic.AllDegreesForm.BigOperatorsLam
namespace IocStepCond
/-- 改写后证明属于Set.Ioc。 -/
theorem iocIff (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
/-- 改写后证明A.idlEqP为零。 -/
theorem stepEqZero_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.idlEqP (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero2]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero]
/-- 改写后证明A.idlEqP恒等式。 -/
theorem stepEqIoc_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (a : ℝ) :
    A.idlEqP (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i)) a := by
  simp only [Set.indicator_apply, iocIff, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact stepEqZero_2 hl h
/-- 改写后证明积分恒等式。 -/
theorem iocEqC (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp
end IocStepCond
/-- 逐点验证IocStepCond。 -/
theorem iocIntegrable : IocStepCond := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [SmMask.D, funext (IocStepCond.stepEqIoc_2 hl), integral_finsetSum _ hint]
  simp only [IocStepCond.iocEqC]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end

/- P.M37680 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace IocSelfNegLeIffAddNonneg
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 化简后证明toAffinePoint_18恒等式。 -/
theorem subEq_131 (C : A.SaturatedFil k R H N z) (u : ℕ) (v : Fin k) :
    PadicValIntENNReal.toAffinePoint_18 C.E v ((u : ℤ), 1) = u - N v := by
  simp [PadicValIntENNReal.toAffinePoint_18, C.exIsFac v, PrimesMass.exMvIdeal, sub_eq_add_neg]
/-- 由2推出radius的上界。 -/
theorem filterLeB {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.mass.le
/-- 由L2F.rBd2推出radius的上界。 -/
theorem rBd2 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.mass y).trans (filterLeB hy)
/-- 由sqEqNonnegLe推出y.mom1的上界。 -/
theorem rBd5 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.mass y).trans (filterLeB hy)
/-- 整理多项式得对数的上界。 -/
theorem logBound_410 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by
  have h := (A.natNeEval2 ℓ).distBd13 y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
  rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (radius y.negShift * (m * radius x.negShift)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by ring
/-- 由线性关系推出和式的上界。 -/
theorem sumBound_21 {E : A.B.SuppDeg k} {q : A.F × A.F} (hp : E.saMvP q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd q).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd q) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd q).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have hlab : BinFm.IntStep (E.rHBd q) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have spanUniv_33 : (E.rHBd q).mom1 = ∑ v, (E.z v).mom1 := E.stepVarEq hp ▸ E.sum3 hp.1
  have inner : t * (E.sumR - (E.rHBd q).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [spanUniv_33, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (rBd5 hlab)
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
/-- 由线性关系推出所需的Fin存在。 -/
theorem primesLeInt (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IsCoprimeInt.primesLeInt hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan]
  linarith
/-- 由多项式不等式推出对数的上界。 -/
theorem logBd45 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hHBound : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hHAux : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hHBound).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith
/-- 由整数约束推出对数的上界。 -/
theorem logBound_327 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)
/-- 化简后证明ht恒等式。 -/
theorem logEq_2 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]
end IocSelfNegLeIffAddNonneg
open IocSelfNegLeIffAddNonneg in
/-- 由多项式不等式推出LogCond_7。 -/
theorem mapNatCastMapIntCast (hEvalGtElim : PadicValIntENNReal.PrimesIsCoprimeCond_2) (midAux_2 : PadicValIntENNReal.LogDegCond_2) : LogCond_7 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.psIdl => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hptAux : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.psIdl) : A.F), 1) := by simp [p]
  have hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)) := hptAux ▸ SubBigOperators.SupportMonomialCond_3.exMvPEval C hs
  have hSLeUniv : C.fiber u = E.rHBd ((p.1 : A.F), (p.2 : A.F)) := by rw [hptAux]; rfl
  have hCardLeR : (E.sumR : ℝ) = k * R := by simp [E, BinFm.Data.sumR, C.range]
  have hlab : BinFm.IntStep (E.rHBd ((p.1 : A.F), (p.2 : A.F))) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hErrBd]
  have hny := rBd2 hlab
  have hNyNonneg := valNN (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift
  rw [hSLeUniv]
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR1
  · have hD := PadicValIntENNReal.iocIntegrable A _ E.sumR (hSLeUniv ▸ SubBigOperators.SupportMonomialCond_3.fin C hs) hlab
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift = 0 := le_antisymm hny hNyNonneg
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.sumR = 0 := by simp [E, BinFm.Data.sumR, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hCardLeR]; exact_mod_cast hR1
  have hnz : ∀ v, radius (E.z v).negShift ≤ R := fun v => (rBd2 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := primesLeInt (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have fldNorm : ∀ v, PadicValIntENNReal.toAffinePoint_18 E v p = u - N v := subEq_131 C u
  have main := hEvalGtElim A E p 𝔓 isCoprime_one_right hp hd
  have sec := midAux_2 A E (2 * E.sumR) (by omega) hR1
  simp only [fldNorm] at main
  rw [logEq_2 hu] at main
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sumBound_21 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := logBound_327 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (radius y.negShift * ∑ v, radius (E.z v).negShift) + L * (radius y.negShift * ∑ v, radius (E.z v).negShift) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (radius (E.z v).negShift * radius y.negShift) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => logBound_410 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valNN _) hNyNonneg)
      exact (IsCoprimeInt.infLeC _ _).trans (logBd45 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, radius (E.z v).negShift ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => radius (E.z v).negShift) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, radius (E.z v).negShift := Finset.sum_nonneg fun v _ => valNN _
  have prod : L * (radius y.negShift * ∑ v, radius (E.z v).negShift) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hCardLeR) hS hS0 (by positivity)) hL
  have hLogEqBy_162 : Real.log (2 * E.H * E.sumR) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.diteEqLeftConstEq, hCardLeR, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogEqLogLeLog_6 : Real.log (2 * (E.sumR : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hCardLeR, mul_assoc]
  rw [hLogEqLogLeLog_6, hCardLeR] at main
  rw [hCardLeR] at mid sec hLogEqBy_162
  simp only [← hy] at mid
  have lab : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.lab]
  have hLabEq_2 : ∀ v, radius (E.z v).negShift = radius (z v).negShift := fun v => by rw [C.lab]
  simp only [Finset.sum_neg_distrib, lab] at sec
  simp only [hLabEq_2] at expIdentityMemSubalgebra prod hS0 ⊢
  have expE : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have hLogEq_108 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have hMulLeMulOfNonnegRightEq_38 := mul_le_mul_of_nonneg_right hLogEqBy_162 (sq_nonneg ((k : ℝ) * R))
  have hLogEq_88 : log7 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold log7; ring
  have powEqZero_11 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
