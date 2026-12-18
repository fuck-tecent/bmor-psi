import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants3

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

/- P.M43863 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Matrix
namespace MatrixSubCond_4
/-- 化简后证明Function.Injective。 -/
theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matZ F s) * matZ F g = 1 := by
  have hmul : matZ F s * matZ F g = (c : F) • 1 := by
    calc matZ F s * matZ F g = matZ F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]
end MatrixSubCond_4
/-- 由线性关系推出MatrixSubCond_4。 -/
theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCond) : MatrixSubCond_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgAux := A.dg.evalNe g S hS (MatrixSubCond_4.injectiveMulVec_2 hc hs)
  have diffExp := mul_le_mul_of_nonneg_left (MatCalculus.logBd122 hq) (FMS.valNonneg5 S)
  rw [addLeCard, SMS.Sub.comapSmEqBot (MatrixSubCond_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubMatrixCond_2
/-- 用外延性验证arAct恒等式。 -/
theorem arithActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arAct W (matZ R (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arEqSum, matZ, projLeftMat]
/-- 用外延性验证arAct恒等式。 -/
theorem arithActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arAct W (matZ R (inclRightMat ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arEqSum, matZ, inclRightMat]
/-- 用外延性验证交恒等式。 -/
theorem submSystemEq_41 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SMS.Sub.comap (matZ A.F (projLeftMat ι κ)) (⊥ : A.M.Sub ι) =
      SMS.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) := by
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.subEqBot3,
    Submodule.mem_bot, arithActionEqInl_2, arithActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩
end SubMatrixCond_2
open SubMatrixCond_2 in
/-- 由线性关系推出SubMatrixCond_2。 -/
theorem cutDirectSumSubms : ∀ (_ : DegSubCond), SubMatrixCond_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerAux := A.dg.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) (SMS.GeneratedBy.bot ι)
      (SMS.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerAux
  rw [addLeCard, submSystemEq_41, hkerAux]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
variable {A : SmMask} {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
/-- 用外延性验证arAct恒等式。 -/
private theorem arHom (x : ι → A.M.W) :
    arAct A.M.W (matZ A.F (inclRightMat κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arEqSum, inclRightMat]
/-- 逐点验证K.map恒等式。 -/
private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (matZ A.F (inclRightMat κ ι)) =
    (⊥ : A.M.Sub κ).directSum K :=
  SMS.Sub.aEqB fun y => by
    simp only [SMS.Sub.specIffTop, SMS.Sub.dirIffInl, SMS.Sub.subIff3, arHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
private theorem matrixEq_475 (q : ℤ) (t : Matrix κ ι ℤ) : matZ A.F (q • t) =
    (q : A.F) • matZ A.F t := by
  ext
  simp
/-- 用外延性验证乘积为一。 -/
private theorem matrixEqOne_76 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMat κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply]
/-- 逐点验证交恒等式。 -/
private theorem submSystemEqBot_7 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SMS.Sub.comap (matZ A.F (q • inclRightMat κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SMS.Sub.subIff3.2 ?_
  have h := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hx.2)
  rw [matrixEq_475, actE, arHom] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)
/-- 逐点验证A.B.globalDefect恒等式。 -/
private theorem matrixEqLog_5 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.globalDefect (q • inclRightMat κ ι) K = FMS.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FMS.rank (K.map (matZ A.F (inclRightMat κ ι))) = FMS.rank K := by
    rw [matrixEqSub_2, FMS.rank_directSum, FMS.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localReal ℓ (q • inclRightMat κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FMS.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)), mul_assoc]
  rw [NumberFieldPrimesPlaceDegData.globalDefect, funext term, ((hasInt q).mul_right (FMS.rank K)).tsum_eq,
      mul_comm]
/-- 整理多项式得SubMatrixCond。 -/
theorem submSystemSub_15 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) (zero : DegSubCond) : SubMatrixCond := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submSystemEqBot_7 hq, matrixEq_475,
      SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.directSum _ _ (SMS.GeneratedBy.bot κ) hK, (zero A).1,
    (zero A).1]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
end

/- P.M91769 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Matrix
namespace MatrixSubCond
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用外延性验证乘积恒等式。 -/
theorem fromRowsEqT (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeftMat κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeftMat]
/-- 改写后证明乘积恒等式。 -/
theorem fromColsEq_5 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明fromRows的上界。 -/
theorem fromRowsLeQ [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [Matrix.one_apply]
    split_ifs <;> simp
/-- 逐点验证交的上界。 -/
theorem submSystemBound_8 (A : SmMask) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) ≤
      SMS.Sub.comap (matZ A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matZ A.F (c • inclRightMat κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arAct A.M.W (matZ A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SMS.Sub.sysActIff.1 hx.2)
  refine SMS.Sub.sysActIff.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arAct8, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arEqSum, Pi.zero_apply, matZ, Matrix.map_apply] at this
    simpa [arEqSum, matZ, inclRightMat] using this
  · simp only [arEqSum, matZ, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRightMat, Matrix.one_apply]
end MatrixSubCond
open MatrixSubCond in
/-- 由线性关系推出MatrixSubCond。 -/
theorem hqNatCastNeZero (mul : ElimCondValuationCond.MatrixSubCond_7) (ratIm : ElimCondValuationCond.MatrixSubCond_4) (proj : ElimCondValuationCond.SubMatrixCond_2)
    (smul : ElimCondValuationCond.SubMatrixCond) (congr : ElimCondValuationCond.MatrixSubCond_6) : MatrixSubCond := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change ElimCondValuationCond.addLeCard A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hkerAux : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) :=
    SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have hmul := mul A (projLeftMat κ ι) g S hS
  rw [fromRowsEqT, congr A g ((q : ℤ) • inclRightMat κ ι) _ (submSystemBound_8 A t _ S),
      smul A _ _ hkerAux hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have himgAux := ratIm A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromColsEq_5 t _)
      (fromRowsLeQ ht)
  have hCutEqMin := proj A (S.map (matZ A.F g)) (SMS.GeneratedBy.map _ hS)
  have hrows := MatCalculus.cardBd11 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatCalculus.logBd147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatCalculus.logBd132 (Fintype.card (κ ⊕ ι))
  rw [FMS.rankMapKer (matZ A.F t) S, add_mul] at himgAux
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open Arithmetic.AllDegreesForm
namespace LogDegCond_2
/-- 由多项式不等式推出对数非负。 -/
theorem logNonneg_19 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
end LogDegCond_2
/-- 由多项式不等式推出LogDegCond_2。 -/
theorem gamSumEmpty (gam : SubBigOperators.PrimesLogCond_2) : LogDegCond_2 := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := LogDegCond_2.logNonneg_19 E.H E.sumR hR
  have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end

/- P.M88702 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace MatrixSubCond_3
variable (A : SmMask)
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]
/-- 由subEqTop5推出A.M.Sub恒等式。 -/
theorem subEqTop_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexMat A.F e) = ⊤ :=
  SMS.Sub.subEqTop5 (mulEqOne_17 A e)
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← subEqTop_19 A e, A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.directSum _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]
/-- 用归纳法证明A.dg.deg为零。 -/
theorem degEqZero_7 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_5, degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degEqZero2
  | succ n ih =>
    rw [← degEq_9 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degEq_5, ih]
/-- 改写后证明A.dg.deg为零。 -/
theorem degEqZero2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degEq_9 A (Fintype.equivFin ι), degEqZero_7]
/-- 改写后证明Summable。 -/
theorem summGtLog {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localReal ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
/-- 分情形证明evalNeElim的上界。 -/
theorem natAbsLeN {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : maxAbs t ≤ N) (k : κ) (j : ι ⊕ κ) : (RedEmptyLeft.evalNeElim t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [RedEmptyLeft.evalNeElim, Matrix.one_apply, h] using hN
    · simp [RedEmptyLeft.evalNeElim, h]
end MatrixSubCond_3
open MatrixSubCond_3 in
/-- 由线性关系推出MatrixSubCond_3。 -/
theorem subDirectSumSubms_2 (volume : MatrixSubCond) (graph : MatrixSubCond_5) : MatrixSubCond_3 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toGsGeo.StepGen ((⊤ : A.M.Sub ι).directSum Λ) := SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ
  have intE := volume A (RedEmptyLeft.evalNeElim t) _ N hS (by omega) (natAbsLeN hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).directSum Λ) ⊓ SMS.Sub.comap (matZ A.F (RedEmptyLeft.evalNeElim t)) ⊥ =
      RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ := by
    rw [RedEmptyLeft.oneApplyEq]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).directSum Λ) = A.dg.deg Λ := by
    rw [A.dg.directSum _ _ (SMS.GeneratedBy.top ι) hΛ, degEqZero2, zero_add]
  have rank : FMS.rank (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal ≤
      A.B.globalDefect (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ) :=
    (summGtLog A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : lamBinEnt (Fintype.card ι + Fintype.card κ) ≤ lamBinEnt (Fintype.card ι + 2 * Fintype.card κ) := monotone4 (by omega)
  rw [ker, split, sizes] at intE
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M36009 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.toGsGeo.StepGen。 -/
private theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 改写后证明E.exIsFac的上界。 -/
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  have le : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)
/-- 用外延性验证E.H至少为一。 -/
private theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exIsFac v = 0 := by
    ext i j
    simpa [h] using natAbsLeLe E v i j
  simpa [zero] using E.one v
/-- 分情形证明maxAbs的上界。 -/
private theorem univSupLePow_2 (e : ℕ) : maxAbs (RedEmptyLeft.co E.exIsFac E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.exIsFac v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natAbsLeLe E v _ _
  have int : |RedEmptyLeft.co E.exIsFac E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [RedEmptyLeft.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using RedEmptyLeft.coeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int
/-- 由线性关系推出PrimesLogCond_2。 -/
theorem oneBoundOneLePow (comap : MatrixSubCond_3) (lam : DegLamCond) : PrimesLogCond_2 := by
  intro A k E e s hR he
  have hH := oneBd4 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (RedEmptyLeft.co E.exIsFac E.R e) (RedEmptyLeft.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lam20 E) hN (univSupLePow_2 E e)
  rw [lam A E, ← RedEmptyLeft.lam7 E.toData E.cast E.one e, Fintype.card_fin, RedEmptyLeft.cardEqSum2,
    ← BinFm.Data.sumR] at law
  have evalNe := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)))
  have hsRange := RedEmptyLeft.logBd9 (e := e) (R := E.sumR) (H := E.H) (m := E.sumR) (by omega) le_rfl hR hH
  rw [RedEmptyLeft.powLeAdd, Real.log_pow] at hsRange
  push_cast at law hsRange
  rw [Real.log_pow] at law
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M60593 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesSupportMonomialCond_7
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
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
theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IntStep y R) {n : A.X ℓ}
    (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  rw [(A.natNeEval2 ℓ).grpOver2 y ((suppMonomialIff.2 hy).finFldRange one_pos) n hn]
  simp only [← A.B.realize_eq_pl]
  exact hy.stepEqIoc (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 A ℓ n) (subEqZero4 A ℓ hn)
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_728 (u : ℤ) (e : ℕ) : matZ A.F (PadicPure.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]
/-- 由整数约束推出属于Finset.Ioc。 -/
theorem iocEqRange3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)
/-- 改写后证明属于Finset.range。 -/
theorem rangeEqSum2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matZMod (e + 1) = E.sumR + ∑ v, (E.z v).mom1 := by
  have largeAux := E.addEqSum2 0
  have zero : FMS.rank (E.sections 0) = 0 := by rw [SMS.Sub.sId2 (E.sections 0) ⊥, FMS.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeAux
  refine (Finset.sum_range_sub (fun e => FMS.rank (E.sections e)) _).trans ?_
  rw [zero, largeAux, A.mass, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]
/-- 逐点验证E.saturatedHull为零。 -/
theorem valEqZero243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SatF.const ⊥ := SatF.ext
      (funext fun e' => (E.bot3 e').trans (SatF.constEqBot2 e').symm)
  rw [e, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqBot6, bot_inf_eq, FMS.rank_bot,
      FMS.rank_bot,
    mul_zero, sub_zero]
/-- 逐点验证E.saturatedHull恒等式。 -/
theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IntStep z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matUnder 1 z R = z.mom1 := by
  have top : E.saturatedHull e = SatF.const ⊤ := SatF.ext
      (funext fun e' => (E.top5 he e').trans (SatF.constEqTop e').symm)
  rw [top, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqTop, top_inf_eq, mulEqPr, sum7,
    Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R - i)), ← hz.addEqRange, FMS.mass,
        (add_sub_cancel_right)]
/-- 用外延性验证E.h恒等式。 -/
theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IntStep z R) : (E.h A.mass).matUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matUnder 1 z R - E.sumR * z.mom1 := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a < 0 then z.mom1 else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a ≤ 0 then z.mom1 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.mom1 else 0) =
      E.sumR * z.mom1 := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [intEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange3 A E fun e => (E.saturatedHull e).matUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionAt]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionAt a = 0 by rw [Data.sectionAt]; omega, valEqZero243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]
end PrimesSupportMonomialCond_7
open PrimesSupportMonomialCond_7 in
/-- 整理多项式得该结论。 -/
theorem finLab (h : PrimesSupportMonomialCond) : PrimesSupportMonomialCond_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.oneInfty hoff.1
  rw [E.stepVarEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [ioc3 A ℓ lab ((A.natNeEval2 ℓ).intgIdL _ 0).2.1]
  simp only [E.stepEqComapNe hoff, ← matrixEq_728]
  rw [iocEqRange3 A E fun e => A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e))) _,
      massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    rangeEqSum2 A E]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.BinFm RMA APF.SMS.Sub Arithmetic.AllDegreesForm
/-- 用外延性验证该结论。 -/
theorem matrixDet_13 : SupportMonomialStepCond_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : oneMat g = (s, 1) := by simp [hg, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesRelCond
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]
/-- 用外延性验证BinFm.monomialRow恒等式。 -/
theorem supportMonomialEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinFm.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 逐点验证BinFm.piSp的上界。 -/
theorem supportMonomialBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明A.B.op的上界。 -/
theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 改写后证明A.B.op的上界。 -/
theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.realize ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).subE2, ← A.B.realize_eq_pl]
  exact (A.B.realize ℓ).mono le_top
/-- 逐点验证V.map的上界。 -/
theorem matrixLeV (a : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
end PrimesRelCond
open PrimesRelCond in
/-- 用外延性验证PrimesRelCond。 -/
theorem hsSub : ∀ (h : SupportMonomialStepCond_2), PrimesRelCond := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.realize ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.psIdl :=
      fun i => BinFm.coordA A.psIdl (j + 1) i * BinFm.symMat g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.realize ℓ (E.sections (j + 1))) ≤ A.B.realize ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono ((SMS.Sub.monoE _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.psIdl A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl (j + 1) i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F (j + 1) i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (C i) * BinFm.symMat !![1, -(s : A.F); 0, 1] (j + 1) =
        BinFm.coordA A.F (j + 1) i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hg,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomialBound_2 _ i
  have htRank : matZ A.psIdl (PadicPure.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g (j + 1) = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    have h0 : matZ A.psIdl (PadicPure.ev 0 (j + 1)) = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) := by
      simpa [matZ] using BinFm.mat69 (Int.castRingHom A.psIdl) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matZ A.psIdl (PadicPure.ev 0 (j + 1))
        = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) * BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinFm.monomialRow (-s, 1) (j + 1) * BinFm.symMat g (j + 1) := by
          rw [BinFm.mat38]
          simp
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have key : (A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixAux_101, htRank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.realize ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.psIdl))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.realize ℓ).mono ((matrixLeV A _ _).trans (L2F.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixEq_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) =
      (E.sections (j + 1)).map (matZ A.F (PadicPure.ev 0 (j + 1))) := by
    rw [RedEmptyLeft.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [matZ] using (BinFm.mat69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        (A.natNeEval2 ℓ).T.rel ((A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Y :=
        MSys.relBd2 _ _ _ _
    _ = A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace KposCeilNatCast
/-- 由线性关系推出幂恒等式。 -/
theorem powEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) :
    radius (E.rHBd p).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.sumR), FMS.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).mom1 - E.sumR *
            (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum E.toData hp.1
  have b := BinFm.Data.sum3 E.toData hp.1
  rw [BinFm.Data.stepVarEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, b]
  linarith
/-- 改写后证明radius恒等式。 -/
theorem sqrtSqValueNonnegEq (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p p' : A.F × A.F} (hp : E.saMvP p)
    (hp' : E.saMvP p') :
    radius (E.rHBd p).negShift = radius (E.rHBd p').negShift := by
  rw [← Real.sqrt_sq (valNN (E.rHBd p).negShift), ← Real.sqrt_sq (valNN (E.rHBd p').negShift),
    powEqRange_2 A E hp, powEqRange_2 A E hp']
end KposCeilNatCast
open KposCeilNatCast in
/-- 清分母后证明PrimesLogCond_5。 -/
theorem kposSupportMonomial (hclosedAux : PadicValIntENNReal.PrimesLogCond_4) (hOneEq_19 : PadicValIntENNReal.PrimesSupportMonomialCond_7) : PrimesLogCond_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.psIdl) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgebraicClosureEq_2 : C.E.saMvP (0, 1) := by simpa using SubBigOperators.SupportMonomialCond_3.exMvPEval C hs0
  have powMemSubm_2 : A.IsFinGenerated (C.E.rHBd (0, 1)) := by
    simpa [SmMask.SaturatedFil.fiber] using SubBigOperators.SupportMonomialCond_3.fin C hs0
  have isIntegralAux_15 : BinFm.IntStep (C.E.rHBd (0, 1)) (k * R) := by
    simpa [SmMask.SaturatedFil.fiber] using SubBigOperators.SupportMonomialCond_3.mulGeVal C hs0
  refine ⟨PadicValIntENNReal.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hclosedAux A C.E hAlgebraicClosureEq_2 s).trans ?_
    have hD := A.valNonneg4 powMemSubm_2
    have diffExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logAux_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diffExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuAux : ∀ v, (((q : ℕ) ^ m : ℕ) : A.psIdl) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposAux : C.E.saMvP ((u : A.F), 1) := by simpa [hu] using SubBigOperators.SupportMonomialCond_3.exMvPEval C hsuAux
  have e0 : C.fiber 0 = C.E.rHBd (0, 1) := by simp [SmMask.SaturatedFil.fiber]
  have e1 : C.fiber ((q : ℕ) ^ m) = C.E.rHBd ((u : A.F), 1) := by simp [SmMask.SaturatedFil.fiber, hu]
  obtain ⟨z', sr8, isIntegralAux, -, totalDegreeEqElim⟩ := A.suppLeDist powMemSubm_2 (BinFm.IntStep.exComputableCase isIntegralAux_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinFm.IntStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralAux
  have G := hOneEq_19 A C.E q hAlgebraicClosureEq_2 vMemSubmodule_2.ne' hKposAux sr8 hSupportMonomialEqBy
  rw [hvu] at G
  push_cast at G
  have addBd2 := BinFm.addBd2 A.mass C.E.toData hk 1 (by simp) (by simpa using hAlgebraicClosureEq_2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  have short := L2F.distBd2 hm z' ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have ContainsSpecialLinearPtsCond : 0 ≤ radius (C.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (C.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (C.E.rHBd (0, 1)).negShift ≤
      (C.E.h A.mass).matUnder 1 z' (R + 1) - z'.mom1 * ∑ v, (C.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCond]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.rHBd (0, 1)).negShift / k) ^ 2 - 2 *
      (radius (C.E.rHBd (0, 1)).negShift / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k ≤
      (A.natNeEval2 q).b ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natNeEval2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, sqrtSqValueNonnegEq A C.E hKposAux hAlgebraicClosureEq_2, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : radius (C.E.rHBd (0, 1)).negShift / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastSeparable.rBd7 hm (Nat.cast_nonneg _) (suppMonomialIff.2 isIntegralAux_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond.geodesicPt (A.natNeEval2 q) _ _ z' (m : ℝ≥0) _ _ hClosedBallMembership hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinAux : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNReal.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNReal.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinAux]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
end

/- P.M80518 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesMatrixCond_3
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.B.realize恒等式。 -/
theorem subE2 : A.B.realize ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.mass, mul_one])
/-- 改写后证明A.B.realize恒等式。 -/
theorem subEqBot : A.B.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 改写后证明交恒等式。 -/
theorem sms4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.realize ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) =
        A.B.realize ℓ S ⊓ SMS.Sub.comap t ⊥ := by
  rw [A.B.realize_inf_comap, subEqBot]
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]
/-- 逐步推得A.B.realize的上界。 -/
theorem grpOverBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.realize ℓ S).map t ≤ A.B.realize ℓ (S.map (matZ A.F t)) :=
  calc (A.B.realize ℓ S).map t = A.B.op ℓ (matZ (𝓞 A.F) t) (A.B.realize ℓ S) := (A.B.matrixAux_101 ℓ t _).symm
    _ ≤ A.B.realize ℓ (S.map (mvPolyFractionRing (matZ (𝓞 A.F) t))) := A.B.matrixSub_2 ℓ _ S
    _ = A.B.realize ℓ (S.map (matZ A.F t)) := by rw [matrixEq_108]
end PrimesMatrixCond_3
/-- 由subE2推出PrimesMatrixCond_3。 -/
theorem subEq_23 : PrimesMatrixCond_3 := fun A ℓ _ _ _ _ t S =>
  ⟨PrimesMatrixCond_3.subE2 A ℓ, PrimesMatrixCond_3.subEqBot A ℓ, PrimesMatrixCond_3.sms4 A ℓ t S,
      PrimesMatrixCond_3.grpOverBound_5 A ℓ t S⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end

/- P.M88198 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace MatrixCondCond_9
open SMS SMS.Sub Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 改写后证明A.B.op的上界。 -/
theorem opSupSupEqRightLe (t : Matrix κ ι A.psIdl) {X Y : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mulEq_230 (s : Matrix μ κ A.psIdl) (t : Matrix κ ι A.psIdl) : mvPolyFractionRing (s * t) =
    mvPolyFractionRing s * mvPolyFractionRing t :=
  Matrix.map_mul (f := algebraMap A.psIdl A.F)
omit [Fintype ι] in
/-- 用外延性验证mvPolyFractionRing为一。 -/
theorem matrixEqOne_80 [DecidableEq ι] : mvPolyFractionRing (1 : Matrix ι ι A.psIdl) = 1 := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_269 [DecidableEq ι] (c : A.psIdl) :
    mvPolyFractionRing (c • (1 : Matrix ι ι A.psIdl)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext i j
  simp [mvPolyFractionRing, matZ]
/-- 由matrixAux_101推出A.B.op恒等式。 -/
theorem matrixEqX [DecidableEq ι] (X : (A.natNeEval2 ℓ).T.toSMS.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.psIdl) X = X := by
  have e := A.B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matZ (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SMS.Sub.matEqS] at e
/-- 逐步推得A.B.realize恒等式。 -/
theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.psIdl} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.realize ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t (A.B.realize ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.realize ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.realize ℓ (S.map (mvPolyFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.realize ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) :=
        opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.realize ℓ S) := by
        rw [SMS.Sub.hIdL, ← mulEq_230, h, matrixEqOne_80, SMS.Sub.matEqS]
/-- 用外延性验证BinFm.linMat恒等式。 -/
theorem matrixMapApplyEq_2 (e : ℕ) : BinFm.linMat (1 : A.psIdl) 0 e =
    matZ (𝓞 A.F) (BinFm.linMat (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinFm.linMat, matZ, Matrix.map_apply]
  split_ifs <;> simp
/-- 由matEqOne15推出所需的r存在。 -/
theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * BinFm.linMat (1 : ℤ) 0 e = 1 :=
  BinFm.matEqOne15 isCoprime_one_left e
/-- 改写后证明A.B.realize恒等式。 -/
theorem arithAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.realize ℓ (Y.map (mvPolyFractionRing (BinFm.linMat (1 : A.psIdl) 0 e))) =
        (A.B.realize ℓ Y).map (BinFm.linMat (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixEq_108]
  exact Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal.PrimesPadicValIntCond.grpOverEq_8 A ℓ hr Y
/-- 改写后证明所需的u存在。 -/
theorem evalEqEval (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.psIdl) (w w' : Matrix (Fin e) (Fin e) A.psIdl),
      u' * u = 1 ∧ w' * w = 1 ∧ BinFm.linMat Q (-s) e = u' * (BinFm.linMat (1 : A.psIdl) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.psIdl s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]
/-- 改写后证明A.B.realize恒等式。 -/
theorem mulEqSubmSystemEq (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.realize ℓ (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) =
        A.B.op ℓ (BinFm.linMat Q (-s) e) (A.B.realize ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    leAntisymmMulEqOneCommEq A ℓ (mul_eq_one_comm.1 hu), arithAllDegreesFormEq, leAntisymmMulEqOneCommEq A ℓ hw,
    ← A.B.matrixAux_101, ← matrixMapApplyEq_2, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem mulEqSubmSystemEq_2 (hM : IsCoprimeMatrixCond) (hL : RelMatrixSubMixedEmbeddingData A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.MatrixCond_4 q n) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) n = A.B.grpPrimes q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    hL.hMulEq_2 q u' u _ n (mul_eq_one_comm.1 hu) hn, NumberFieldPrimesPlaceDegData.grpPrimes, arithAllDegreesFormEq,
    CSys.limEqInfCommEq hr (A.B.isPurerank q _).1 n.pt.2, ← NumberFieldPrimesPlaceDegData.grpPrimes,
        hL.hMulEq_2 q w w' S n hw hn]
omit [Fintype ι] in
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_165 [DecidableEq ι] (c : ℤ) :
    matZ (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.psIdl) • (1 : Matrix ι ι A.psIdl) := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明S.map恒等式。 -/
theorem sEq_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (mvPolyFractionRing l)).map (mvPolyFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SMS.Sub.hIdL, ← mulEq_230, hr, matrixEq_269, SMS.Sub.smulSmulEq hu,
      SMS.Sub.matEqS]
/-- 改写后证明交恒等式。 -/
theorem smsEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolyFractionRing l) ⊓ SMS.Sub.comap (mvPolyFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mulEq_230, hr, matrixEq_269,
    SMS.Sub.comapSm6 hu, SMS.Sub.comapIffVal4, inf_bot_eq, SMS.Sub.subEqBot2]
/-- 改写后证明A.B.relGrpOver_4恒等式。 -/
theorem eNNRealEq_14 (hM : IsCoprimeMatrixCond) {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.psIdl)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} (hr : r * BinFm.linMat (Q : A.psIdl) (-s) e = (Q : A.psIdl) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FMS.rank S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := PrimesMatrixCond_5.relEqReal14 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (subEq_23 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SMS.Sub.matEqS, show matZ A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS] at hk
  rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, sEq_26 A hQ hr, mulEqSubmSystemEq A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.psIdl) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.psIdl) by
      push_cast; rfl, ← matrixEq_165, A.B.matrixAux_101,
    A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ S).1.1 _ hq]
  exact hk
/-- 由Finset.range构造primesAux_6。 -/
def primesAux_6 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime
/-- 由整数约束推出属于primesAux_6。 -/
theorem primesEqLog_2 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp
/-- 由整数约束推出localHeight的上界。 -/
theorem logBound_127 {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.psIdl}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.psIdl) ^ (e - 1 - a)) : localHeight x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Aux) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.psIdl) ^ (e - 1 - a) : A.psIdl) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc localHeight x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _
/-- 由monotone推出秩的上界。 -/
theorem cardBound_204 (S : A.M.Sub ι) : FMS.rank S ≤ Fintype.card ι := by
  have h := FMS.strictrank.monotone (le_top : S ≤ ⊤)
  rwa [FMS.rankmass, A.mass, mul_one] at h
end MatrixCondCond_9
open MatrixCondCond_9 in
/-- 由多项式不等式推出MatrixCondCond_9。 -/
theorem logMulNonneg : MatrixCondCond_9 := by
  intro hM hD A q n s Q e S himageA hn hQ hc hs hS
  obtain ⟨r, hr, hNormLeX⟩ := hD A.psIdl s (Q : A.psIdl) e
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Aux)
  obtain ⟨-, K⟩ := himageA.2 r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) _ (primesAux_6 Q)
    (SMS.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          e * Real.log Q * FMS.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FMS.rank S := fun ℓ => by
      rw [eNNRealEq_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [smsEqBot A hQ hr, sEq_26 A hQ hr,
      (Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond.degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulEqSubmSystemEq_2 A hM himageA.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FMS.valNonneg5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have diffExp := Real.log_nonneg hQ1Aux
  have hmid : FMS.rank S * Real.log Q ≤ e * Real.log Q * FMS.rank S - FMS.rank S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FMS.rank S = 0 := le_antisymm (by simpa using hlg) hValueNonneg_53
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FMS.rank S * logFinrank_6 A.F ≤ e * logFinrank_6 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]
/-- 用外延性验证BinFm.monomialRow恒等式。 -/
private theorem supportMonomialEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinFm.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 逐点验证BinFm.piSp的上界。 -/
private theorem supportMonomialBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明A.B.op的上界。 -/
private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 改写后证明A.B.op的上界。 -/
private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.realize ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).subE2, ← A.B.realize_eq_pl]
  exact (A.B.realize ℓ).mono le_top
/-- 逐点验证V.map的上界。 -/
private theorem matrixLeV (c : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
/-- 由A.B.matrixSub_2推出A.B.op的上界。 -/
private theorem matrixLeGrpOver (c : A.psIdl) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V) ≤ A.B.realize ℓ V :=
  (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono (matrixLeV A _ _))
/-- 用外延性验证A.B.op恒等式。 -/
private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.realize ℓ V) = A.B.realize ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.psIdl)) =
      matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixAux_101, A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ V).1.1 _ hm0, hvAux, Nat.cast_zero,
    CSys.sId (A.B.isPurerank ℓ V).1.1]
/-- 逐步推得A.B.op恒等式。 -/
private theorem matrixEq_822 (c d : A.psIdl) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.psIdl) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.realize ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.realize ℓ V)) := by
            rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.psIdl))
        (A.B.realize ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.realize ℓ V) := by
      rw [← matrixEq_387, mul_comm, h]
/-- 用外延性验证PrimesStepCond_2。 -/
theorem subStep : PrimesStepCond_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.psIdl := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, (N v : A.psIdl); 0, 1] with hg
  set srMvP2 : Fin e → Matrix Unit (Fin e) A.psIdl := fun i => BinFm.coordA A.psIdl e i * BinFm.symMat g e with hCf
  have hG : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => Z j).map
      (BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (BinFm.symMat (C.E.g v) e) :=
      iInf_le (fun w => (BinFm.piSp fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (BinFm.symMat (C.E.g w) e)) v
    rwa [C.E.cast v, C.exIsFac v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (srMvP2 i) (A.B.realize ℓ (C.E.sections e)) ≤ A.B.realize ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono ((SMS.Sub.monoE _ hG).trans ?_))
    have hgn : matZ A.F (PrimesMass.exMvIdeal (N v)) * g.map (algebraMap A.psIdl A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matZ, PrimesMass.exMvIdeal, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl e i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F e i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (srMvP2 i) * BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e =
        BinFm.coordA A.F e i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hgn,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomialBound_2 _ i
  have htRank : BinFm.monomialRow (s, (Q : A.psIdl)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) * srMvP2 i := by
    have h1 : BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -(N v : A.psIdl); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    calc BinFm.monomialRow (s, (Q : A.psIdl)) e
        = BinFm.monomialRow (s, (Q : A.psIdl)) e * BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = BinFm.monomialRow (u, (Q : A.psIdl)) e * BinFm.symMat g e := by
          rw [BinFm.mat38]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcmCore : ∀ i : ℕ, ((m ^ i : ℕ) : A.psIdl) * (u ^ i * (Q : A.psIdl) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.psIdl) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [htRank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.realize ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.psIdl))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLe A ℓ _ (coef i)).trans ?_
  rw [matrixEq_822 A ℓ _ _ (hm' i) (hcmCore i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixEq_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.realize ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixEq_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M46014 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace NeTopOfTsumNeTopCardIoc
variable {A : SmMask} {k : ℕ}
/-- 改写后证明A.B.localReal不等。 -/
theorem topDistinct_3 (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e) ≠ ⊤ := by
  have sum := A.dg.summable (PadicPure.ev 0 e) (E.sections e) (E.submSys2 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 用反证法证明属于A.B.relReal2。 -/
theorem stepBoundAux_39 (frobFiber : PadicValIntENNReal.PrimesRelCond) (E : A.B.SuppDeg k) {s u : A.psIdl} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PadicValIntENNReal.rangeToReal A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := E.stepVarEq h0 ▸ E.oneInfty h0.1
  have hI1 : BinFm.IntStep (E.rHBd ((s : A.F), 1)) E.sumR := E.stepVarEq h1 ▸ E.oneInfty h1.1
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relReal2, e0, e1]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relReal2, e0]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le (((A.B.realize ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ (A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))).toReal := by
    intro j _
    have hstepA := frobFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, NumberFieldPrimesPlaceDegData.relReal2]
    push_cast
    exact ENNReal.toReal_mono (topDistinct_3 E ℓ (j + 1)) hstepA
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (j + 1))
        (E.sections (j + 1))).toReal :=
        Finset.sum_le_sum hinAux
    _ = PadicValIntENNReal.rangeToReal A E ℓ := rfl
/-- 由多项式不等式推出对数的上界。 -/
theorem logBd9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        logAux_6 2000 k R H := by
  have diffExp : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logAux_6
  push_cast at diffExp hsq ⊢
  nlinarith [mul_nonneg hsq diffExp]
end NeTopOfTsumNeTopCardIoc
open NeTopOfTsumNeTopCardIoc in
/-- 由线性关系推出PrimesStepCond。 -/
theorem toRealZero (hclosedAux : PadicValIntENNReal.PrimesLogCond_4) (frobFiber : PadicValIntENNReal.PrimesRelCond) : PrimesStepCond := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.saMvP (0, 1) := by
    have h := SubBigOperators.SupportMonomialCond_3.exMvPEval C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.saMvP ((s : A.F), 1) := SubBigOperators.SupportMonomialCond_3.exMvPEval C hsN
  have hSummableEqBy : C.fiber 0 = C.E.rHBd (0, 1) := by simp [SmMask.SaturatedFil.fiber]
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  set inrEqSubm : ℝ := ∑ v, A.D (z v) - A.D (C.fiber 0) + logAux_6 2000 k R H with hBelowMemRange
  set f : ℤ → ℝ := fun a => A.B.indepCondNorm q (u ^ G) ((C.fiber 0).step a)
      ((C.fiber s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubm := by
    classical
    set S := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedAux A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.relReal2 ℓ (u ^ G) ((C.E.rHBd (0, 1)).step a)
            ((C.E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NumberFieldPrimesPlaceDegData.indepCondNorm, Finset.mul_sum, SmMask.SaturatedFil.fiber, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PadicValIntENNReal.rangeToReal A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (stepBoundAux_39 frobFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PadicValIntENNReal.rangeToReal A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubm := by
          rw [hBelowMemRange, hSummableEqBy]
          linarith [logBd9 k R H]
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubm) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace CardUnitLogOne
/-- 改写后证明PadicPure.ev至多为一。 -/
theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicPure.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicPure.dep2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']
end CardUnitLogOne
/-- 由线性关系推出SubDegCond_4。 -/
theorem arithAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), SubDegCond_4 := by
  intro comonAux A e S hS
  have h := comonAux A (PadicPure.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOne.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace NotIsCoprimeZeroZeroCeilIntCast
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 用反证法证明max至少为一。 -/
theorem oneLeMax2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h
/-- 由整数约束推出和式的上界。 -/
theorem matrixLeMax (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [monomialRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)
/-- 由整数约束推出和式恒等式。 -/
theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) =
      (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx]
  exact congrArg (fun t => (E.sections (j + 1)).map t) (mat69 (Int.castRingHom A.F) p (j + 1))
end NotIsCoprimeZeroZeroCeilIntCast
open NotIsCoprimeZeroZeroCeilIntCast in
/-- 由线性关系推出该结论。 -/
theorem arithAllDegreesForm_35 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), IsCoprimeSupportMonomialCond := by
  intro comonAux A k E p j hcop hp hj
  have pos := oneLeMax2 hcop
  have K := comonAux A (monomialRow p (j + 1)) (E.sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (finAux_5 A E (j + 1)) (pow_ne_zero j (by omega)) (matrixLeMax p j)
  rw [addEqStepAux A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : lamBinEnt (j + 1 + 1) ≤ lamBinEnt (4 * E.sumR + 1) := monotone4 (by omega)
  have h₀ := valNonneg22 (4 * E.sumR + 1)
  have hK : addLeCard A (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEnt
          (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepAux A E hp j]
    exact K
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace TopAddHasSumLe
open Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
/-- 改写后证明幂的上界。 -/
theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)
/-- 由整数约束推出BinFm.matA290的上界。 -/
theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.matA290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.matA290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
/-- 由整数约束推出BinFm.mat296的上界。 -/
theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.mat296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.mat296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
variable (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) =
    matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_165 [DecidableEq ι] (q : ℤ) : matZ A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明S.map恒等式。 -/
theorem sEq_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matZ A.F l)).map (matZ A.F t) = S := by
  rw [SMS.Sub.hIdL, ← mul45, h, matrixEq_165,
    SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.matEqS]
/-- 改写后证明交恒等式。 -/
theorem smsEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mul45, h, matrixEq_165,
    SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4, inf_bot_eq,
        SMS.Sub.subEqBot2]
/-- 改写后证明S.map的上界。 -/
theorem submSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ≤ SMS.Sub.comap (matZ A.F t - matZ A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SMS.Sub.comapSmIff3, SMS.Sub.comapEqV, ← PrimesMatrixCond_7.subEq_48, ← mul45,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matZ A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    SMS.Sub.comapEqTop]
  exact le_top
/-- 改写后证明秩的上界。 -/
theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    padicValInt ℓ q * FMS.rank S ≤ (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
  have hNeA : A.B.localReal ℓ t (S.map (matZ A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslCore : (S.map (matZ A.F l)).map (matZ A.F s) = S := by
    simpa using sEq_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subEq_23 A ℓ t (q • s) (S.map (matZ A.F l)) (submSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subEq_23 A ℓ q s _ hq, hslCore] at hNeA ⊢
  rw [ENNReal.toReal_add (fun h' => hNeA (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
/-- 由线性关系推出对数的上界。 -/
theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    FMS.rank S * Real.log |(q : ℝ)| ≤ A.B.globalDefect t (S.map (matZ A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasInt q).mul_left (FMS.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith
/-- 由多项式不等式推出A.dg.deg的上界。 -/
theorem degBoundAux_7 (comonAux : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toGsGeo.StepGen S) :
    A.dg.deg (S.map (matZ A.F l)) ≤ A.dg.deg S - FMS.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEnt
        (2 * e + 1) := by
  have hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l)) := SMS.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonAux A t (S.map (matZ A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [smsEqBot A hq h, sEq_26 A hq h, (degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mulBoundAux_180 e (L := FMS.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SMS.Sub.sId2 S ⊥, FMS.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith
end TopAddHasSumLe
open TopAddHasSumLe in
/-- 由整数约束推出SubIsCoprimeCond。 -/
theorem arithAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), SubIsCoprimeCond := by
  intro comonAux A p e S hcop hS
  obtain ⟨s, hs⟩ := BinFm.matEqOne15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end

/- P.M70586 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 由dep推出DepStdCond_3。 -/
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond)
    (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8)
    (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK.num sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  refine ⟨⟨q, R.mvPEqEval q m, R.F, logLeRk2 K dep ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.le,
    ((A.natNeEval2 q).intgIdL _ 0).2.1, R.depFilter, fun α => ⟨(r.kind.2 α ▸ (r.size (algMap K dep τ α)).1 :),
        (r.size _).2⟩, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ =>
        ⟨R.sub19 q m ω, ((A.natNeEval2 q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPDvdEval K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩
/-- 汇集finishAux、transfer等数据。 -/
structure SchemeBranchSmoothCurveIntegralData : Prop where
  finishAux : HeightTransferCond_16
  arithAllDegreesForm_7 : HeightTransferCond_22
  transfer : HeightTransferCond
  finishAux_9 : HeightTransferCond_23
  finishAux_4 : HeightTransferCond_8
  finishAux_3 : HeightTransferCond_11
  finishAux_6 : HeightTransferCond_14
  finishAux_10 : HeightTransferCond_15
  finishAux_12 : HeightTransferCond_26
  finishAux_15 : HeightTransferCond_9
  finishAux_8 : HeightTransferCond_12
  finishAux_11 : HeightTransferCond_13
  finishAux_2 : HeightTransferCond_10
  finishAux_17 : HeightTransferCond_19
  heightTransferHlocMon : HeightTransferCond_27
  finishAux_7 : HeightTransferCond_20
  midpoint : HeightTransferCond_18
  finishAux_5 : HeightTransferCond_17
  finishAux_13 : TypCondCardCondCond_2
  finishAux_14 : HeightTransferDepCondCond_5
  finishAux_16 : ArithAllDegreesFormCond_35
/-- 由定义得OrderReduction。 -/
theorem transferHeightTransfer (arith : ∃ A : AGG, PrimesMatrixCond A) (extend : NumberFieldCond_14)
    (bGt : ModelCondCond_3) (finishAux_18 : NumberFieldPrimesCond)
    (finrankFinrankPos_4 : NumberFieldCond_13) (finishAux_19 : NumberFieldIndicatorEq)
    (level : MaxLogCond_4) (evalEqPow : SchemeBranchSmoothCurveIntegralData)
    (st : BirationalData) : OrderReduction := by
  have finishAux : NumberFieldCond_3 := evalEqPow.finishAux finishAux_18
  have arithAllDegreesForm_7 : NumberFieldExpCond_2 := evalEqPow.arithAllDegreesForm_7
  have transfer : HtTransferA := evalEqPow.transfer finishAux
  have finishAux_9 : ArithAllDegreesFormCond_12 := evalEqPow.finishAux_9
  have finishAux_4 : TypCond_2 := evalEqPow.finishAux_4
  have finishAux_3 : SubmDecCond := evalEqPow.finishAux_3
  have finishAux_6 : SubmFamCond := evalEqPow.finishAux_6
  have finishAux_10 : SubmElimCond := evalEqPow.finishAux_10
  have finishAux_12 : SubmFamCond_2 := evalEqPow.finishAux_12 finishAux transfer finishAux_4
  have finishAux_15 : SubmCardCond_7 := evalEqPow.finishAux_15 finishAux transfer finishAux_4 finishAux_3
  have finishAux_8 : PminInjectiveCond := evalEqPow.finishAux_8 finishAux arithAllDegreesForm_7
  have finishAux_11 : SubmTopCond := evalEqPow.finishAux_11 finishAux finishAux_4 finishAux_8
  have finishAux_2 : SubmLocCond_2 := evalEqPow.finishAux_2 finishAux transfer finishAux_4
  have finishAux_17 : SubmLocCond_4 := evalEqPow.finishAux_17
  have heightTransferHlocMon : SubgroupEquivCardCond := evalEqPow.heightTransferHlocMon finishAux transfer finishAux_17
  have finishAux_7 : SubgroupEquivCond := evalEqPow.finishAux_7 transfer heightTransferHlocMon
  have midpoint : PlaceMatrixCond := evalEqPow.midpoint
  have finishAux_5 : SubmCond_15 := evalEqPow.finishAux_5 finishAux_4 finishAux_3
  have finishAux_13 : MetricSpaceDistCond := evalEqPow.finishAux_13
  have finishAux_14 : CardMembershipCardCond := evalEqPow.finishAux_14
  have finishAux_16 : PrimesResCond := evalEqPow.finishAux_16 finishAux_18
  have finish : SubmSubgroupEquivCond := st.finish finishAux finishAux_9 finishAux_4 finishAux_3
  have liouvilleAux_54 : BaseLiftCond := st.liouvilleAux_54 finishAux finishAux_4 finishAux_3 finishAux_6 finish
  have liouvilleAux_50 : BddDeg := st.liouvilleAux_50 finishAux transfer finishAux_6 finishAux_5 finish
  have liouvilleAux_65 : ElimLogCond := st.liouvilleAux_65 finishAux arithAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6 finishAux_8
      finishAux_13 finish
  have liouvilleAux_70 : CardCond_9 := st.liouvilleAux_70 finishAux finishAux_9 finishAux_4 finishAux_3 finishAux_6
      finishAux_15 finish
  have liouvilleAux_47 : ElimLogCond_2 := st.liouvilleAux_47 finishAux finishAux_3 finishAux_6 finishAux_10 finish
  have liouvilleAux_53 : NumberFieldCond_7 := st.liouvilleAux_53 finrankFinrankPos_4
  have codeEquivFin : RankInjOnCond := st.codeEquivFin
  have liouvilleAux_68 : MatrixMatrixCondCond := st.liouvilleAux_68 codeEquivFin
  have swapAt : SubmIsUnitCond := st.swapAt finishAux_4 codeEquivFin
  have liouvilleAux_58 : TopBotCond_4 := st.liouvilleAux_58 finishAux_4 codeEquivFin
  have hflatCharZero : TopBotCond_3 := st.hflatCharZero finishAux_6
  have liouvilleAux_66 : SubmTopCond_3 := st.liouvilleAux_66 finishAux finishAux_11 codeEquivFin
  have liouvilleAux_69 : SubmTopCond_2 := st.liouvilleAux_69 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12 finishAux_9
      swapAt liouvilleAux_66
  have liouvilleAux_31 : PrimesSubgroupEquivCond_2 := st.liouvilleAux_31
  have hMap_30 : TopBotCond_2 := st.hMap_30 finishAux arithAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6
      finishAux_12
    finishAux_9 finishAux_13 finish codeEquivFin liouvilleAux_58 liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_64 : BoundedDegreeCond_5 := st.liouvilleAux_64 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12
      finishAux_9 finish
    codeEquivFin swapAt liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_51 : MatrixCondCond_2 := st.liouvilleAux_51 finishAux finishAux_3 finishAux_6 finish liouvilleAux_54 liouvilleAux_50
      codeEquivFin liouvilleAux_68
  have liouvilleAux_55 : BaseCardCond := st.liouvilleAux_55 arithAllDegreesForm_7 liouvilleAux_54 liouvilleAux_70 codeEquivFin hflatCharZero
      liouvilleAux_64 liouvilleAux_51
  have liouvilleAux_61 : LiftSingleCond := st.liouvilleAux_61 liouvilleAux_54 liouvilleAux_50 liouvilleAux_65 liouvilleAux_70 liouvilleAux_47
  have liouvilleAux_46 : CardMembershipBaseCond := st.liouvilleAux_46 liouvilleAux_54 liouvilleAux_61
  have liouvilleAux_62 : CardSubmEqCond := st.liouvilleAux_62 liouvilleAux_54 codeEquivFin hflatCharZero hMap_30 liouvilleAux_51
  have liouvilleAux_60 : SubmEqPhaseCond := st.liouvilleAux_60 liouvilleAux_62 liouvilleAux_55 liouvilleAux_51
  have liouvilleAux_56 : CardCond_17 := st.liouvilleAux_56 arithAllDegreesForm_7 codeEquivFin hflatCharZero liouvilleAux_64 liouvilleAux_55
      liouvilleAux_60
    liouvilleAux_51
  have arithCond : ArithCond_8 := st.arithCond transfer
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 finishAux transfer finishAux_4 finishAux_3 finishAux_2 arithCond
  have liouvilleAux_6 : DepMatrixDepCond := st.liouvilleAux_6
  have liouvilleAux_26 : SubmLocCond := st.liouvilleAux_26 finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_5 : SubmCardCond_5 := st.liouvilleAux_5 finishAux_6
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 finishAux finishAux_9 finishAux_3 finishAux_12 arithCond
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13
  have liouvilleAux_45 : StdSubmCond := st.liouvilleAux_45 finishAux finishAux_4 finishAux_3 finishAux_15 liouvilleAux_6
  have liouvilleAux_29 : SubmSubgroupEquivCond_3 := st.liouvilleAux_29 finishAux arithAllDegreesForm_7 finishAux_3 finishAux_11
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 finishAux arithAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29
  have liouvilleAux_67 : SubmSubgroupEquivCond_2 := st.liouvilleAux_67 finishAux transfer finishAux_3 finishAux_5 arithCond
  have exMatDiagonal : BlockCopies := st.exMatDiagonal arithCond liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_67
  have upperBound : PrimesSubCond_2 := st.upperBound
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe
  have liouvilleAux : DepCond_3 := st.liouvilleAux
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 finishAux_9 liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 finishAux_9 liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal
  have pointRep : DepStdCond := st.pointRep finishAux transfer liouvilleAux arithCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
      liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 finishAux liouvilleAux liouvilleAux_38 liouvilleAux_5
  have denDom : ExplicitInequalitiesCond := st.denDom midpoint liouvilleAux_4
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 liouvilleAux_15 denDom
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 finishAux_2 finishAux_7 arithCond liouvilleAux_15 liouvilleAux_11
      liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 liouvilleAux liouvilleAux_38 liouvilleAux_5 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 liouvilleAux liouvilleAux_38 liouvilleAux_5
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 finishAux_4 liouvilleAux_6
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 finishAux_2 liouvilleAux liouvilleAux_4 arithCond liouvilleAux_2
      liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 finishAux_2 arithCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 liouvilleAux liouvilleAux_4 liouvilleAux_45 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 arithCond
      liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 finishAux finishAux_4 finishAux_3 arithCond
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 finishAux
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 finishAux liouvilleAux liouvilleAux_5 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 finishAux liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 finishAux_2 arithCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 finishAux_2 arithCond liouvilleAux_6 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 liouvilleAux_6 liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence arithAllDegreesForm_7 arithCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29
      liouvilleAux_19
    liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3
      linearIndependentFintypeCardLe
    liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction finishAux arithAllDegreesForm_7 liouvilleAux liouvilleAux_5 liouvilleAux_8
      liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28
  have othersAux : DepStdCond_2 := st.othersAux
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 arithAllDegreesForm_7 liouvilleAux_28
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 liouvilleAux_6
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15
      liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq
      liouvilleAux_22
    liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  have liouvilleAux_52 : NumberFieldLogFinrankCond_2 := st.liouvilleAux_52
  have liouvilleAux_18 : ContainsSpecialLinearCardCond_10 := st.liouvilleAux_18 finishAux_14
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30
  have liouvilleAux_57 : SubmCond_19 := st.liouvilleAux_57 liouvilleAux_30
  have liouvilleAux_63 : SubmInsertRangeCond := st.liouvilleAux_63 finishAux_18 liouvilleAux_18 liouvilleAux_30
  have liouvilleAux_49 : SubmCond_21 := st.liouvilleAux_49 liouvilleAux_30 liouvilleAux_57 liouvilleAux_63 liouvilleAux_46
  have liouvilleAux_48 : LogFinrankSubmCond := st.liouvilleAux_48 arithAllDegreesForm_7 liouvilleAux_30
  have liouvilleAux_59 : LogFinrankSubmCond_2 := st.liouvilleAux_59 finishAux arithAllDegreesForm_7 finishAux_3 liouvilleAux_54 liouvilleAux_56 liouvilleAux_30
      liouvilleAux_57
    liouvilleAux_63 liouvilleAux_49
  intro F _ _ T s m J hyp one hJA
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempDeg A₀
  obtain ⟨B, dg, elimA3⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.UFRep.powBoundAux_74 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := liouvilleAux_52 F T.n m J n0 nm hJA
  obtain ⟨G⟩ := finishAux_19 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := liouvilleAux_53 F
  obtain ⟨s₁, s₂⟩ := liouvilleAux_18 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, facBd, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : SmMask := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, pMemIdeal⟩ := finishAux_16 (A := A) S₀ ξ (bGt A) (S₀.hValueNonneg_3.trans num.zilberHeights.2.1) cont
  have pre : sm22 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, facBd, pMemIdeal, sizes, elimA3⟩
  exact liouvilleAux_43 (A := A) T (insertRangeSubm S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨liouvilleAux_48 pre, (liouvilleAux_59 pre).1, (liouvilleAux_59 pre).2⟩ hyp one rfl tol
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
