import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry2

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

/- P.M04525 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
/-- 由Fin构造ComputableIrr。 -/
abbrev ComputableIrr (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
open Classical in
/-- 按条件分段定义matrixFinrank_3。 -/
def matrixFinrank_3 (ι : Type) : Matrix (ι × ComputableIrr F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x
open Classical in
/-- 按条件分段定义matrixFinrank_4。 -/
def matrixFinrank_4 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x
/-- 逐点定义matrixAux_198。 -/
def matrixAux_198 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × ComputableIrr F) (ι × ComputableIrr F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_21 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_17 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证和式恒等式。 -/
private theorem reprEq_24 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证和式恒等式。 -/
private theorem reprEq_23 (x : 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_12 (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [reprEq_24, reprEq_23, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
/-- 改写后证明和式恒等式。 -/
private theorem reprEq_9 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : ComputableIrr F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
/-- 用外延性验证乘积为一。 -/
theorem matrixFinrankEqOne [DecidableEq ι] : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      reprEq_21, reprEq_17, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]
/-- 用外延性验证乘积为一。 -/
theorem matrixFinrankEqOne_2 [DecidableEq ι] : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [matrixFinrank_3, matrixFinrank_4, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    reprEq_12, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixFinrankEqMatrix (t : Matrix κ ι (𝓞 F)) :
    matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t) = matrixAux_198 e t * matrixFinrank_3 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [matrixFinrank_3, matrixAux_198, funcGtCardEq, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, reprEq_24, reprEq_23, reprEq_9, -Fintype.sum_sum_type]
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixEq_192 (t : Matrix κ ι ℤ) : funcGtCardEq ω (matZ (𝓞 F) t) = matrixAux_109 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [funcGtCardEq, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matrixAux_198恒等式。 -/
theorem matrixEq_228 (t : Matrix κ ι ℤ) : matrixAux_198 e (matZ (𝓞 F) t) = matrixAux_109 (ComputableIrr F) t := by
  ext k i
  simp only [matrixAux_198, matZ, matrixAux_109, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_18 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_198 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : matrixAux_198 e g = matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g) *
      matrixFinrank_4 ω e ι := by
    rw [matrixFinrankEqMatrix, Matrix.mul_assoc, matrixFinrankEqOne_2, Matrix.mul_one]
  have hR : Function.Injective (funcGtCardEq ω g).mulVec := StableProdCongrApply.injectiveMatrix_16 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (funcGtCardEq ω g) 0 0 (funcGtCardEq ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (matrixFinrank_3 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne] using congrArg (matrixFinrank_4 ω e κ).mulVec h
  have hC' : Function.Injective (matrixFinrank_4 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrixFinrankEqOne_2] using congrArg (matrixFinrank_3 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))
omit [Fintype ι] [Fintype κ] in
/-- 由he推出matrixAux_198的上界。 -/
theorem matrixExp (he : ReprExpCond e) (t : Matrix κ ι (𝓞 F)) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    |(matrixAux_198 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M71744 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
/-- 用外延性验证X.comap恒等式。 -/
private theorem comapSubmEqSubmSystem_2 {R : Type} [CommRing R] {M : SMS.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.comap a).directSum (X'.comap a') = SMS.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.directSum X') :=
  SMS.Sub.ext fun x => by
    simp only [SMS.Sub.dirIffInl, SMS.Sub.sysActIff, arEqElim2, arEqZero, add_zero, zero_add]
    rfl
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 由AGG.ratIm构造subAux_51。 -/
def subAux_51 (S : B.M.Sub ι) : A.M.Sub (ι × ComputableIrr F) :=
  AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.comap恒等式。 -/
private theorem submSystemEqBot_3 :
    SMS.Sub.comap (matZ ℚ (matrixFinrank_3 ω e ι)) (⊥ : A.M.Sub (ι × ComputableIrr F)) = ⊥ := by
  classical
  exact SMS.Sub.comapSmEqBot (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8])
omit [Fintype κ] in
/-- 改写后证明SMS.Sub.map恒等式。 -/
private theorem submSystemEq_30 (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
/-- 改写后证明AGG.dirSp恒等式。 -/
private theorem evalDistinctEq_13 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    AGG.dirSp (AGG.ratIm t X) (AGG.ratIm t X) =
        AGG.ratIm (Matrix.fromBlocks t 0 0 t) (AGG.dirSp X X) := by
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [MatCalculus.mat140, SMS.Sub.dirSubmodules6]
/-- 改写后证明subAux_51恒等式。 -/
theorem subEqEvalDistinct (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (mvPolyFractionRing t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.st.map, StableProdCongrApply.matrixOfApplyEq ω parAux_2.b_eq, ← MatCalculus.evalNeE,
      ← matrixFinrankEqMatrix,
    MatCalculus.evalNeE]
  exact congrArg _ (evalDistinctEq_13 _ _)
/-- 用外延性验证subAux_51恒等式。 -/
theorem matrixEqEvalDistinct_2 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (matZ F t) : B.M.Sub κ) =
        AGG.ratIm (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) := by
  have h : (matZ F t : Matrix κ ι F) = mvPolyFractionRing (matZ (𝓞 F) t) := by ext; simp [mvPolyFractionRing, matZ]
  rw [h, subEqEvalDistinct, matrixEq_228]
/-- 改写后证明subAux_51恒等式。 -/
theorem matrixEqProdCongr (f : ι ≃ κ) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S.map (reindexMat F f) : B.M.Sub κ) =
      AGG.reindexSp (f.prodCongr (Equiv.refl (ComputableIrr F))) (subAux_51 parAux_2 e S) := by
  rw [← StableProdCongrApply.applyCastEq, matrixEqEvalDistinct_2, StableProdCongrApply.prodCongrEq, AGG.ratIm,
    StableProdCongrApply.applyCastEq]
/-- 逐步推得subAux_51恒等式。 -/
theorem comapSubmEqSubmSystem (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.comap (matZ F t) : B.M.Sub ι) =
      SMS.Sub.comap (matZ ℚ (matrixAux_109 (ComputableIrr F) t)) (subAux_51 parAux_2 e S) := by
  classical
  have hV := matrixFinrankEqMatrix ω e (matZ (𝓞 F) t)
  rw [matrixEq_192, matrixEq_228] at hV
  have hN : Matrix.fromBlocks (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0 (matrixAux_109 (Fin (finrank ℚ F)) t) *
      matrixFinrank_4 ω e ι = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
    calc _ = matrixFinrank_4 ω e κ * (matrixFinrank_3 ω e κ * Matrix.fromBlocks
          (matrixAux_109 (Fin (finrank ℚ F)) t) 0 0
            (matrixAux_109 (Fin (finrank ℚ F)) t)) * matrixFinrank_4 ω e ι := by
          rw [← Matrix.mul_assoc, matrixFinrankEqOne, Matrix.one_mul]
      _ = matrixFinrank_4 ω e κ * matrixAux_109 (ComputableIrr F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrixFinrankEqOne_2,
              Matrix.mul_one]
  unfold subAux_51
  dsimp only [AGG.dirSp, AGG.ratIm]
  rw [parAux_2.st.comap, StableProdCongrApply.matrixOfApplyEq_2, comapSubmEqSubmSystem_2, ← MatCalculus.mat140,
      submSystemEq_30,
    submSystemEq_30, SMS.Sub.comapEqV, SMS.Sub.comapEqV, ← MatCalculus.cast3, ← MatCalculus.cast3, hN]
/-- 改写后证明交恒等式。 -/
theorem submSystemEqMatrix (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (matrixAux_198 e t) (subAux_51 parAux_2 e S) := by
  have hX : parAux_2.st.e ι (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) =
      AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
    rw [map_inf, parAux_2.st.comap, map_bot, StableProdCongrApply.matrixOfApplyEq ω parAux_2.b_eq]
    rfl
  have hZImpl : AGG.dirSp (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S))
      (AGG.restrictedKernel (funcGtCardEq ω t) (parAux_2.st.e ι S)) =
      AGG.restrictedKernel (matrixFinrank_3 ω e κ * Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t))
        (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)) := by
    dsimp only [AGG.dirSp, AGG.restrictedKernel]
    rw [MatCalculus.cast3, ← SMS.Sub.comapEqV, submSystemEqBot_3,
      MatCalculus.mat140, MatCalculus.dirEqComap2]
  unfold subAux_51
  rw [hX, hZImpl, matrixFinrankEqMatrix, MatCalculus.evalNe4]
/-- 整理多项式得秩恒等式。 -/
theorem finrankEq_10 (S : B.M.Sub ι) : FMS.rank (subAux_51 parAux_2 e S) =
    2 * (finrank ℚ F : ℝ) * FMS.rank S := by
  have h := FMS.rankMapKer (matZ ℚ (matrixFinrank_3 ω e ι)) (AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S))
  rw [submSystemEqBot_3, inf_bot_eq, FMS.rank_bot, add_zero, FMS.rank_directSum, parAux_2.st.logAbs,
    Fintype.card_fin] at h
  rw [subAux_51, AGG.ratIm, ← h]
  ring
/-- 由AGG.sub16推出A.StepGen。 -/
theorem wordAux_2 {S : B.M.Sub ι} (hS : B.StepGen S) : A.StepGen (subAux_51 parAux_2 e S) :=
  AGG.sub16 _ (AGG.smsSubmodules (parAux_2.word ι S hS) (parAux_2.word ι S hS))
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M72821 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']
/-- 改写后证明arAct恒等式。 -/
private theorem arithActionEq_95 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明arAct恒等式。 -/
private theorem arithActionEq_93 (f : ι → ι') (y : ι' × ComputableIrr F → W)
    (a : ι × Fin (finrank ℚ F)) :
    arAct W (matZ ℚ (matrixFinrank_4 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      arAct W (matZ ℚ (matrixFinrank_4 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [arEqSum, matZ, Matrix.map_apply, matrixFinrank_4, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
/-- 改写后证明SMS.Sub.map恒等式。 -/
private theorem submSystemEq_34 {M : SMS.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SMS.Sub.map (matZ ℚ (matrixFinrank_3 ω e ι)) Z =
        SMS.Sub.comap (matZ ℚ (matrixFinrank_4 ω e ι)) Z := by
  classical
  exact SMS.Sub.comapSmE (by rw [← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8])
    (by rw [← MatCalculus.cast3, matrixFinrankEqOne, MatCalculus.one8]) Z
end Helpers
/-- 逐点验证属于U.1。 -/
private theorem arithActionMembership_15 {M : SMS.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => arAct M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => arAct M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [arEqSum, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明subAux_51恒等式。 -/
theorem directSumSubmsEqEquiv_2 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    subAux_51 parAux_2 e (S.directSum S' : B.M.Sub (ι ⊕ κ)) =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ (ComputableIrr F)).symm
          (AGG.dirSp (subAux_51 parAux_2 e S) (subAux_51 parAux_2 e S')) := by
  unfold subAux_51
  rw [StableProdCongrApply.directSumSubmsEqEquiv parAux_2.st]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submSystemEq_34, submSystemEq_34, submSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [MatCalculus.iffSub, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.sysActIff, SMS.Sub.sysActIff,
      SMS.Sub.dirIffInl,
    SMS.Sub.dirIffInl, SMS.Sub.dirIffInl, MatCalculus.iffSub, MatCalculus.iffSub, SMS.Sub.dirIffInl,
        SMS.Sub.dirIffInl]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    arithActionEq_95 ω e (Sum.inl : ι → ι ⊕ κ),
        arithActionEq_95 ω e (Sum.inr : κ → ι ⊕ κ),
    arithActionEq_93 ω e (Sum.inl : ι → ι ⊕ κ),
        arithActionEq_93 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm
/-- 改写后证明subAux_51恒等式。 -/
theorem actEq_8 (g : renamingGroup MAI) (S : B.M.Sub ι) :
    subAux_51 parAux_2 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (subAux_51 parAux_2 e S) := by
  unfold subAux_51
  rw [parAux_2.act, ← WordComm.app23]
  exact ((A.act.hom g).app_map _ _).symm
/-- 改写后证明subAux_51恒等式。 -/
theorem submSystemEq_25 (U : A.M.Sub Unit) : subAux_51 parAux_2 e (B.ext U) = SMS.Sub.pi fun _ :
    ComputableIrr F => U := by
  classical
  unfold subAux_51
  rw [parAux_2.zEqW]
  dsimp only [AGG.ratIm, AGG.dirSp]
  rw [submSystemEq_34]
  refine SMS.Sub.aEqB fun y => ?_
  rw [SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.smsIff, SMS.Sub.smsIff, SMS.Sub.smsIff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : arAct A.M.W (matZ ℚ (matrixFinrank_3 ω e Unit))
        (arAct A.M.W (matZ ℚ (matrixFinrank_4 ω e Unit)) y) = y := by
      rw [arAct4, ← MatCalculus.cast3, matrixFinrankEqOne_2, MatCalculus.one8, arEqEval]
    rw [← hy]
    exact arithActionMembership_15 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => arithActionMembership_15 U _ y hz (Sum.inl ((), q)),
      fun q => arithActionMembership_15 U _ y hz (Sum.inr ((), q))⟩
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M95301 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
omit parAux_2 in
/-- 改写后证明对数的上界。 -/
theorem logBound_319 (he : ReprExpCond e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, localHeight (g k i) ≤ c) :
    Real.log (maxAbs (matrixAux_198 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hNeA : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (StableProdCongrApply.valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × ComputableIrr F) × (ι × ComputableIrr F) => (matrixAux_198 e g p.1 p.2).natAbs)
  rw [maxAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixAux_198 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (localHeight (g p.1.1 p.2.1)) := by
    rw [localHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le
/-- 由多项式不等式推出对数的上界。 -/
theorem degBoundAux_9 (d : ArakDeg A) (he : ReprExpCond e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.StepGen S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, localHeight (g k i) ≤ c) :
    d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolyFractionRing g) : B.M.Sub ι) = S := SMS.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := subAux_51 parAux_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := wordAux_2 parAux_2 e hS
  have h := d.ratIm (matrixAux_198 e g) Y hY (injectiveMatrix_18 e hg)
  rw [← subEqEvalDistinct parAux_2 e g S] at h
  have hUnfoldE := WordComm.valNonneg29 (matrixAux_198 e g) hY
  have hlg : FMS.rank Y ≤ m * (D + D) := by
    refine (FMS.strictrank.monotone le_top).trans_eq ?_
    rw [FMS.rankmass, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (StableProdCongrApply.valueNonneg_84 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (maxAbs (matrixAux_198 e g)) := Real.log_natCast_nonneg _
  have diffExp := logBound_319 e he g c hc
  have hmgCore := StableProdCongrApply.cardBd11 (matrixAux_198 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmgCore
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprodA : FMS.rank Y * Real.log (maxAbs (matrixAux_198 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg diffExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * (D + D) := by positivity
  have hAddEqAddMul_2 : logCost (matrixAux_198 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmgCore.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMLeD)
  have hr := StableProdCongrApply.valueNonneg_48 F
  have hr' : 0 ≤ m * (D + D) * logRootDiscriminant F := mul_nonneg hMLeD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold logFinrank_2
  nlinarith
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M66626 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 改写后证明A.localReal恒等式。 -/
theorem matrixEqMul_32 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_198 e t) (subAux_51 parAux_2 e S) =
        2 * A.localReal ℓ (funcGtCardEq ω t) (parAux_2.st.e ι S) := by
  classical
  have hV : matrixFinrank_4 ω e ι * matrixFinrank_3 ω e ι = 1 := matrixFinrankEqOne ω e
  have hV' : matrixFinrank_3 ω e ι * matrixFinrank_4 ω e ι = 1 := matrixFinrankEqOne_2 ω e
  have hVLeK : matrixFinrank_4 ω e κ * matrixFinrank_3 ω e κ = 1 := matrixFinrankEqOne ω e
  have hPowLePowLeftEq : matZ ℚ (matrixFinrank_4 ω e ι) * matZ ℚ (matrixFinrank_3 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV, MatCalculus.one8]
  have hMatrixFinrankEq : matZ ℚ (matrixFinrank_3 ω e ι) * matZ ℚ (matrixFinrank_4 ω e ι) = 1 := by
    rw [← MatCalculus.cast3, hV', MatCalculus.one8]
  have hMatrixFinrankEq_2 : matZ ℚ (matrixFinrank_4 ω e κ) * matZ ℚ (matrixFinrank_3 ω e κ) = 1 := by
    rw [← MatCalculus.cast3, hVLeK, MatCalculus.one8]
  have hc := matrixFinrankEqMatrix ω e t
  set Z := AGG.dirSp (parAux_2.st.e ι S) (parAux_2.st.e ι S)
  have ha := AGG.relEqEvalNe ℓ (matrixAux_198 e t) (matrixFinrank_3 ω e ι) Z
  have hb := AGG.relEqEvalNe ℓ (matrixFinrank_3 ω e κ)
      (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z
  rw [AGG.localImInverse ℓ hV, add_zero] at ha
  rw [AGG.localImInverse ℓ hVLeK, zero_add] at hb
  have hkbCore : AGG.restrictedKernel (matrixFinrank_3 ω e κ)
      (AGG.ratIm (Matrix.fromBlocks (funcGtCardEq ω t) 0 0 (funcGtCardEq ω t)) Z) = ⊥ := by
    rw [AGG.restrictedKernel, SMS.Sub.comapSmEqBot hMatrixFinrankEq_2, inf_bot_eq]
  rw [hkbCore, AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hc] at hb
  have hka : AGG.restrictedKernel (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) =
      AGG.ratIm (matrixFinrank_3 ω e ι) (AGG.restrictedKernel (matrixAux_198 e t * matrixFinrank_3 ω e ι) Z) := by
    rw [AGG.ratIm, AGG.ratIm, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, SMS.Sub.comapSmE hMatrixFinrankEq hPowLePowLeftEq, AGG.restrictedKernel,
        AGG.restrictedKernel,
      SMS.Sub.comapSmId3, SMS.Sub.comapEqV, MatCalculus.cast3, Matrix.mul_assoc, hMatrixFinrankEq, Matrix.mul_one]
  rw [hka, AGG.grpOver3 ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, add_zero] at ha
  show A.localReal ℓ (matrixAux_198 e t) (AGG.ratIm (matrixFinrank_3 ω e ι) Z) = _
  rw [← ha, hb, AGG.localDiagonal, two_mul]
/-- 改写后证明A.localReal恒等式。 -/
theorem matrixEqFinrank_3 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.localReal ℓ (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.localReal ℓ t S := by
  have h := matrixEqMul_32 parAux_2 e ℓ (matZ (𝓞 F) t) S
  rw [matrixEq_228, matrixEq_192, ← parAux_2.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]
omit parAux_2 e in
/-- 改写后证明维数恒等式。 -/
theorem primesMatrix_4 (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S =
        A.localReal ℓ (funcGtCardEq ω t) (rkEqSm.st.e ι S) := by
  have hp := (rkEqSm.pow ℓ).rel (B.realize ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.realize ℓ S))
  rw [Fintype.card_fin, rkEqSm.hGrpOverEq_5, rkEqSm.e_op, rkEqSm.hGrpOverEq_5, rkEqSm.st.map,
      StableProdCongrApply.matrixOfApplyEq ω rkEqSm.b_eq] at hp
  exact hp
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M54622 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
section Cut
variable {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 逐点验证SMS.Sub.comap恒等式。 -/
private theorem submSystemEqFlat (X : A.M.Sub ((ι ⊕ κ) × n)) :
    SMS.Sub.comap (matZ ℚ (matrixAux_109 n (inclRightMat ι κ))) X = AGG.flat (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  simp only [SMS.Sub.sysActIff, StableProdCongrApply.arithActionEq_70, MatCalculus.arHom, MatCalculus.iffSub]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl
/-- 逐点验证AGG.ratIm恒等式。 -/
private theorem evalDistinctEqElim (X : A.M.Sub ((ι ⊕ κ) × n)) :
    AGG.ratIm (matrixAux_109 n (projLeftMat ι κ)) X = AGG.firstProj (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) := by
  refine SMS.Sub.aEqB fun y => ?_
  dsimp only [AGG.ratIm]
  rw [SMS.Sub.specIffTop, SMS.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), MatCalculus.iffSub.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApply.arithActionEq_70, MatCalculus.arEqInl]
  · rintro ⟨x, hx, rfl⟩
    rw [MatCalculus.iffSub] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [StableProdCongrApply.arithActionEq_70, MatCalculus.arEqInl]
end Cut
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 逐点验证A.globalDefect恒等式。 -/
private theorem finrankEq_48 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.globalDefect (matrixAux_109 (ComputableIrr F) t) (subAux_51 parAux_2 e S) = 2 * finrank ℚ F * B.globalDefect t S := by
  simp only [AGG.globalDefect, AGG.toRealE, matrixEqFinrank_3, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, NumberFieldPrimesPlaceDegData.globalDefect, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring
/-- 逐点定义degFinrank。 -/
def degFinrank (d : ArakDeg A) (he : ReprExpCond e) : NumberFieldDegSubDegData d B where
  deg S := d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F)
  summable t S hS := StableProdCongrApply.summRankNe parAux_2 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (wordAux_2 parAux_2 e hS)) (by positivity)
  directSum S S' hS hS' := by
    rw [directSumSubmsEqEquiv_2, d.reindex _ _ (AGG.smsSubmodules (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS')),
      d.directSum _ _ (wordAux_2 parAux_2 e hS) (wordAux_2 parAux_2 e hS'), add_div]
  reindex f S hS := by
    rw [matrixEqProdCongr, d.reindex _ _ (wordAux_2 parAux_2 e hS)]
  act g := fun S hS => by
    rw [actEq_8, d.act _ _ (wordAux_2 parAux_2 e hS)]
  evalNe g S hS hg := by
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (ComputableIrr F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.ratIm (matrixAux_109 (ComputableIrr F) g) (subAux_51 parAux_2 e S) (wordAux_2 parAux_2 e hS)
      (StableProdCongrApply.injectiveMulVec_6 hg)
    rw [← matrixEqEvalDistinct_2, StableProdCongrApply.leAntisymmSupLeEq_3, StableProdCongrApply.cardEq_50,
      finrankEq_48, finrankEq_10, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := wordAux_2 parAux_2 e hS
    have h := d.cut _ (AGG.sub16 (reindexMat ℚ (Equiv.sumProdDistrib _ _ (ComputableIrr F))) hX)
    rw [d.reindex _ _ hX, StableProdCongrApply.equivEq_11, finrankEq_48, ← submSystemEqFlat,
      ← evalDistinctEqElim, ← comapSubmEqSubmSystem, ← matrixEqEvalDistinct_2] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrixSub_7 g S c hS hg hc := degBoundAux_9 parAux_2 e d he g S c hS hg hc
  hDegEq U hU := by
    rw [submSystemEq_25, MatCalculus.subEqDeg d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := StableProdCongrApply.finrankStrictBound_4 (𝔽 := F)
    push_cast
    field_simp
    ring
/-- 由定义得秩恒等式。 -/
theorem degFinrankEqDeg (d : ArakDeg A) (he : ReprExpCond e) (S : B.M.Sub ι) :
    (degFinrank parAux_2 e d he).deg S = d.deg (subAux_51 parAux_2 e S) / (2 * finrank ℚ F) :=
  rfl
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M03917 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF SMS
section flatAux_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem matrixEq_281 (t : Matrix κ ι R) : matrixAux_109 n t = mat307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixAux_109, mat307, h]
  · simp [matrixAux_109, mat307, h, Ne.symm h]
omit [Fintype n] in
/-- 分情形证明mat307恒等式。 -/
theorem matrixEq_724 (t : Matrix κ ι R) :
    mat307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [mat307, Matrix.kroneckerMap_apply]
  · simp [mat307, Matrix.kroneckerMap_apply, h, Ne.symm h]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    mat307 n (s * t) = mat307 n s * mat307 n t := by
  rw [matrixEq_724, matrixEq_724, matrixEq_724, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
omit [Fintype n] in
/-- 改写后证明mat307为一。 -/
theorem matrixEqOne_81 [DecidableEq ι] : mat307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixEq_724, Matrix.one_kronecker_one]
/-- 改写后证明乘积为一。 -/
theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    mat307 n s * mat307 n t = 1 := by
  rw [← matrixEq_793, h, matrixEqOne_81]
end flatAux_17
section Flat
variable {R : Type} [CommRing R] {M : SMS R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]
/-- 取subAux_106为flat.symm (U.pow (Unit × n))。 -/
def subAux_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exSubalgAlgIndep n).Sub Unit :=
  flat.symm (U.pow (Unit × n))
/-- 用外延性验证flat恒等式。 -/
theorem flatEq_9 (U : M.Sub Unit) : flat ((subAux_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.evalSm3 (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.evalSm3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.evalSm3.symm
/-- 用外延性验证flat恒等式。 -/
theorem flatEq_4 (A : (M.exSubalgAlgIndep n).Sub ι) (B : (M.exSubalgAlgIndep n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap
        (selA R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.dirIffInl (M := M.exSubalgAlgIndep n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSmIff2.trans Sub.dirIffInl)
omit [Fintype ι] in
/-- 改写后证明乘积为一。 -/
theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
end Flat
end Arithmetic.AllDegreesForm
end
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section UFRep
variable {n : Type} [Fintype n] [Nonempty n]
/-- 化简后证明基数非零。 -/
theorem cardNeZero_12 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]
omit [Nonempty n] in
/-- 由natCast_ne_top推出基数不等。 -/
theorem cardDistinct_3 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
omit [Nonempty n] in
/-- 化简后证明基数恒等式。 -/
theorem cardIff_4 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]
/-- 化简后证明基数不等。 -/
theorem cardIff_5 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, cardNeZero_12 (n := n)]
/-- 由mul_div_cancel推出基数恒等式。 -/
theorem cardEqA_2 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel cardNeZero_12 cardDistinct_3
/-- 化简后证明Tendsto的等价刻画。 -/
theorem tendstoIff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [cardEqA_2] using ENNReal.Tendsto.const_mul h
        (Or.inr (cardDistinct_3 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (cardNeZero_12 (n := n)))
end UFRep
section CMS
variable (N : CMS.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]
/-- 由比值定义relFlat。 -/
def relFlat {ι : Type} [Fintype ι] (A B : (N.toSMS.exSubalgAlgIndep n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n
omit [Nonempty n] in
/-- 改写后证明SMSMap2。 -/
theorem relFlat_2 : SMSMap2 (N.toSMS.exSubalgAlgIndep n) (relFlat N n) where
  relEqZero h := by rw [relFlat, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  hRelE A B := by rw [relFlat, relFlat, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [relFlat, relFlat, relFlat, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [relFlat, relFlat, OrderIso.map_sup, flatmap, flat2, N.rel_map]
/-- 用上确界定义exSubalgAlgIndep。 -/
def CMS.exSubalgAlgIndep : CMS.{0} ℤ where
  toMSys := MSys.srMap (N.toSMS.exSubalgAlgIndep n) (relFlat N n) (relFlat_2 N n)
  strict h := flat.le_iff_le.1 (N.strict (cardIff_4.1 h))
  complete :=
    { up := fun A mono fin => by
        have powLeAck : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB
      down := fun A anti fin => by
        have powLeAck : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB }
end CMS
section Equiv
variable (N : LatSys.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由N.map_mem'推出属于N.L。 -/
theorem LatSys.comapSubmMembership_2 (e : κ ≃ ι) {X : N.toSMS.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selA ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX
/-- 由selEqOne推出N.shift恒等式。 -/
theorem LatSys.shiftEq_23 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, LatSys.comapSubmMembership_2 N e X.2⟩).1 =
        (N.shift s κ X).1.comap (selA ℤ e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2
/-- 由定义得N.shift恒等式。 -/
theorem LatSys.shiftEq_4 (s : ℝ) {X Y : N.toSMS.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv
section LatSys
variable (N : LatSys.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 由flat构造sublatticeSub_5。 -/
def sublatticeSub_5 (ι : Type) [Fintype ι] : Sublattice ((N.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB
omit [DecidableEq n] [Nonempty n] in
/-- 由定义得属于sublatticeSub_5。 -/
theorem sublatticeSubIffFlat {ι : Type} [Fintype ι] {A : (N.toSMS.exSubalgAlgIndep n).Sub ι} :
    A ∈ sublatticeSub_5 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl
/-- 组合各分量定义sublatticeSub_11。 -/
def sublatticeSub_11 (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le
/-- 由sublatticeSub_11构造sublatticeSub_7。 -/
def sublatticeSub_7 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o sublatticeSub_5 N n ι :=
  (sublatticeSub_11 N n ι).trans ((N.shift s (ι × n)).trans (sublatticeSub_11 N n ι).symm)
variable {N n}
omit [DecidableEq n] [Nonempty n] in
/-- 验证flat恒等式。 -/
theorem flatEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    flat (sublatticeSub_7 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 验证sublatticeSub_11恒等式。 -/
theorem sublatticeSubEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_11 N n ι (sublatticeSub_7 N n s ι A) = N.shift s (ι × n) (sublatticeSub_11 N n ι A) :=
  (sublatticeSub_11 N n ι).apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 由flatEq_9推出flat恒等式。 -/
theorem flatEq_8 (ι : Type) [Fintype ι] : flat ((subAux_106 n N.o).pow ι) = N.o.pow (ι × n) :=
  flatEq_9 N.o
variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem sublatticeSubMembership_3 (ι : Type) [Fintype ι] : (subAux_106 n N.o).pow ι ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, flatEq_8]
  exact N.pow_mem _
omit [DecidableEq n] in
/-- 改写后证明relFlat不等。 -/
theorem relFlatDistinct (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) :
    relFlat N.toCMS n A ((subAux_106 n N.o).pow ι) ≠ ∞ ∧
        relFlat N.toCMS n ((subAux_106 n N.o).pow ι) A ≠ ∞ := by
  rw [relFlat, relFlat, flatEq_8, cardIff_5, cardIff_5]
  exact N.fin _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem comapSubmMemSublatticeSub (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A ⊓ B.comap t ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_inf, flat2]
  exact N.inf_comap_mem _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem sublatticeSubMembership_5 (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A.map t ⊔ B ∈ sublatticeSub_5 N n κ := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatmap]
  exact N.map_sup_mem _ _ hA _ hB
omit [Nonempty n] in
/-- 改写后证明sublatticeSub_5等条件同时成立。 -/
theorem sublatticeSubMembership_16 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_5 N n ι, A.map t ∈ sublatticeSub_5 N n κ) ∧ ∀ A ∈ sublatticeSub_5 N n ι,
        A.comap s ∈ sublatticeSub_5 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [sublatticeSubIffFlat, flatmap]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).1 _ hA
  · rw [sublatticeSubIffFlat, flat2]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).2 _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem directSumSubmsMemSublattice_2 (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_5 N n κ) : A.directSum B ∈ sublatticeSub_5 N n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat, flatEq_4]
  exact LatSys.comapSubmMembership_2 N _ (N.directSum_mem _ hA _ hB)
omit [DecidableEq n] in
/-- 化简后证明属于sublatticeSub_5。 -/
theorem bMemSublatticeSub (A : ℕ → (N.toSMS.exSubalgAlgIndep n).Sub ι) (B : (N.toSMS.exSubalgAlgIndep n).Sub ι)
    (hA : ∀ k, A k ∈ sublatticeSub_5 N n ι)
    (hB : Tendsto (fun k => relFlat N.toCMS n (A k) B + relFlat N.toCMS n B (A k)) atTop (𝓝 0)) :
    B ∈ sublatticeSub_5 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendstoIff (n := n)).1 ?_)
  simpa only [relFlat, ENNReal.add_div] using hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明和式恒等式。 -/
theorem sublatticeSubEq_6 (s t : ℝ) (ι : Type) [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_7 N n (s + t) ι A = sublatticeSub_7 N n s ι (sublatticeSub_7 N n t ι A) :=
  (sublatticeSub_11 N n ι).injective <| by rw [sublatticeSubEqShift, sublatticeSubEqShift, sublatticeSubEqShift,
                                    N.shift_add]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明relFlat恒等式。 -/
theorem relFlatEq (s : ℝ) (ι : Type) [Fintype ι] (A B : sublatticeSub_5 N n ι) :
    relFlat N.toCMS n (sublatticeSub_7 N n s ι A).1 (sublatticeSub_7 N n s ι B).1 =
        relFlat N.toCMS n A.1 B.1 := by
  rw [relFlat, relFlat, flatEqShift, flatEqShift, N.rel_shift_shift]
omit [DecidableEq n] in
/-- 改写后证明subAux_106的上界。 -/
theorem sublatticeSubEqENNReal_2 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (subAux_106 n N.o).pow ι ≤ (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ∧
      relFlat N.toCMS n (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ((subAux_106 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((subAux_106 n N.o).pow ι), sublatticeSubMembership_3 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.pow_mem (ι × n)⟩).1 :=
          LatSys.shiftEq_4 N s (flatEq_8 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flatEqShift, e, flatEq_8]
    exact (N.pow_le_shift_and_rel_eq s (ι × n) hs).1
  · rw [relFlat, flatEqShift, e, flatEq_8, (N.pow_le_shift_and_rel_eq s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right cardNeZero_12 cardDistinct_3]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_3 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s κ ⟨_, sublatticeSubMembership_5 N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1.map t ⊔ (sublatticeSub_7 N n s κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_sup, flatmap]) _
    (N.map_sup_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_map_sup s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flatmap, flatEqShift, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_2 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s ι ⟨_, comapSubmMemSublatticeSub N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1 ⊓ (sublatticeSub_7 N n s κ B).1.comap t := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_inf, flat2]) _
    (N.inf_comap_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_inf_comap s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat2, flatEqShift, flatEqShift]
omit [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_4 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : sublatticeSub_5 N n ι) :
    (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).1 A.1 A.2⟩).1 =
        (sublatticeSub_7 N n r ι A).1.map t ∧
      (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).2 A.1 A.2⟩).1 =
          (sublatticeSub_7 N n r ι A).1.comap s := by
  have h' := matrixEqOne_47 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flatmap t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flatmap, flatEqShift]
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flat2 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat2, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明sublatticeSub_7恒等式。 -/
theorem sublatticeSubEq_5 (r : ℝ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n r (ι ⊕ κ) ⟨_, directSumSubmsMemSublattice_2 N n A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n r ι A).1.directSum (sublatticeSub_7 N n r κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N r (flatEq_4 A.1 B.1) _
    (LatSys.comapSubmMembership_2 N _ (N.directSum_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((LatSys.shiftEq_23 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.directSum_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_directSum r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flatEq_4, flatEqShift, flatEqShift]
/-- 逐点定义exSubalgAlgIndep。 -/
def LatSys.exSubalgAlgIndep : LatSys.{0} ℤ where
  toCMS := CMS.exSubalgAlgIndep N.toCMS n
  o := subAux_106 n N.o
  L := sublatticeSub_5 N n
  pow_mem := sublatticeSubMembership_3 N n
  fin := relFlatDistinct N n
  inf_comap_mem := comapSubmMemSublatticeSub N n
  map_sup_mem := sublatticeSubMembership_5 N n
  map_mem' := sublatticeSubMembership_16 N n
  directSum_mem := directSumSubmsMemSublattice_2 N n
  closed := bMemSublatticeSub N n
  shift := sublatticeSub_7 N n
  shift_add := sublatticeSubEq_6 N n
  rel_shift_shift := relFlatEq N n
  pow_le_shift_and_rel_eq := sublatticeSubEqENNReal_2 N n
  shift_map_sup := fun s {_ _} [_] [_] t A B => sublatticeSubEq_3 N n s t A B
  shift_inf_comap := fun s {_ _} [_] [_] t A B => sublatticeSubEq_2 N n s t A B
  shift_map_and_comap := fun r {_ _} [_] [_] [_] t s h A => sublatticeSubEq_4 N n r t s h A
  shift_directSum := fun r {_ _} [_] [_] A B => sublatticeSubEq_5 N n r A B
end LatSys
end Arithmetic.AllDegreesForm
end
end
end

/- P.M50729 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
open scoped Kronecker
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n]
  (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]
/-- 由funcGtCardEq构造matrixAux_293。 -/
def matrixAux_293 (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEq_207 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis n R S) (x : S) :
    funcGtCardEq b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, Matrix.kroneckerMap_apply]
  · simp [funcGtCardEq, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
variable {ι}
omit [DecidableEq n] in
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_22 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]
/-- 用外延性验证matZ恒等式。 -/
private theorem leftMulMatrixEq_5 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [matZ, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← reprEq_22 ω hb (a * ω i)]
  rfl
variable [Fintype ι]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_342 (a b : 𝓞 𝔽) : matrixAux_293 ω ι (a * b) =
    matrixAux_293 ω ι a * matrixAux_293 ω ι b := by
  simp only [matrixAux_293, matrixEq_207, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]
/-- 改写后证明matrixAux_293恒等式。 -/
theorem matrixEq_294 (q : ℤ) : matrixAux_293 ω ι (q : 𝓞 𝔽) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [matrixAux_293, matrixEq_207, hq, map_zsmul, map_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
/-- 分情形证明matZ恒等式。 -/
theorem matrixEq_313 (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (matrixAux_293 ω ι a) = funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [matrixAux_293, matrixEq_207, matrixEq_207, ← leftMulMatrixEq_5 ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [matZ, Matrix.kroneckerMap_apply]
  · simp [matZ, Matrix.kroneckerMap_apply, h]
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_15 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    Function.Injective (matrixAux_293 ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have mulLeAdd : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (matrixAux_293 ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [matrixAux_293, matrixEq_207, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← mulLeAdd, ← mulLeAdd, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'
/-- 改写后证明maxAbs的上界。 -/
private theorem univSupLeB {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (maxAbs t : ℝ) ≤ B := by
  have hle : maxAbs t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)
omit [DecidableEq n] in
/-- 整理多项式得所需的C存在。 -/
private theorem reprNonneg_4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤
    C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set BaseVarArithActionCond := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hAlgebraMapMemO : ∀ (x : 𝓞 𝔽) j, |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        integralBasis_repr_apply] at h
    have h' : |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (BaseVarArithActionCond j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k := by
    have h := congrArg (fun y => ω.repr y k) (BaseVarArithActionCond.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  calc |∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k|
      ≤ ∑ j, |(BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAlgebraMapMemO x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (BaseVarArithActionCond j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring
/-- 用反证法证明所需的C存在。 -/
theorem logLeAdd_3 :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ localHeight a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := reprNonneg_4 ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hLogEq_4
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(matrixAux_293 ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hprodA : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have isPrimeMemOrMem := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : matrixAux_293 ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [matrixAux_293, matrixEq_207, Matrix.kroneckerMap_apply,
            Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hprodA hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hLogEq_4]; linarith) isPrimeMemOrMem
    · have e : matrixAux_293 ω ι a (k, k') (i, i') = 0 := by
        simp [matrixAux_293, matrixEq_207, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) isPrimeMemOrMem
  have hsup := univSupLeB (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ localHeight a := Real.log_nonneg (le_max_left _ _)
  have realAux_80 : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (maxAbs (matrixAux_293 ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have isPrimeMemOrMem : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ Real.log (K * house (a : 𝔽)) :=
          Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) isPrimeMemOrMem.ne'
      _ ≤ Real.log K + localHeight a := by
          gcongr
          exact Real.log_le_log isPrimeMemOrMem (le_max_right _ _)
      _ = localHeight a + Real.log K := add_comm _ _
/-- 借助单调性证明logCost的上界。 -/
theorem cardBd11 {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold logCost
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Arithmetic.AllDegreesForm
end
end

/- P.M88399 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明AGG.ratIm恒等式。 -/
theorem evalDistinctEq_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : AGG.ratIm (matrixAux_293 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [AGG.ratIm, matrixEq_313 ω E.b E.b_eq (ι := ι), ← E.st.map, SMS.Sub.smulSmulEq (IsUnit.mk0 _ ha'),
    SMS.Sub.matEqS]
/-- 用外延性验证维数恒等式。 -/
private theorem submSystemEqBot_5 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matZ ℚ (matrixAux_293 ω ι b * matrixAux_293 ω ι a) =
        matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrixEq_342, mul_comm, ← hb, matrixEq_294]
    ext i j
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι b)) ⊥) :=
        SMS.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by
        rw [SMS.Sub.comapEqV, hinv, SMS.Sub.comapSm6 (IsUnit.mk0 _ hN), SMS.Sub.comapIffVal4]
/-- 改写后证明乘积恒等式。 -/
theorem mulEqAdd_20 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (a * b)) (E.st.e ι S) =
      A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) + A.localReal ℓ (matrixAux_293 ω ι b) (E.st.e ι S) := by
  have h := AGG.relEqEvalNe ℓ (matrixAux_293 ω ι a) (matrixAux_293 ω ι b) (E.st.e ι S)
  rw [evalDistinctEq_15 E S hb, AGG.restrictedKernel, submSystemEqBot_5 ha, inf_bot_eq, AGG.subEqBot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← matrixEq_342] at h
  exact h
/-- 用外延性验证A.localReal恒等式。 -/
theorem eNNRealEq_6 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FMS.rank S)) := by
  have h1 : matZ ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matZ, Matrix.one_apply]
  rw [matrixEq_294, AGG.localzsmul ℓ hq, AGG.localImInverse ℓ (Matrix.one_mul 1), zero_add, AGG.ratIm, h1,
    SMS.Sub.matEqS, E.st.logAbs, Fintype.card_fin]
/-- 由nonempDeg推出A.localReal不等。 -/
theorem topDistinct (hS : A.StepGen (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempDeg A
  exact AGG.matNe ℓ (d.summable _ _ hS)
/-- 用外延性验证A.globalDefect恒等式。 -/
theorem finrankEq_17 (char : NumberFieldNormFinrankCond_2) (hS : A.StepGen (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.globalDefect (matrixAux_293 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S * normFinrank a := by
  obtain ⟨d⟩ := nonempDeg A
  have hlg : FMS.rank (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S := by rw [E.st.logAbs, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := logLeAdd_3 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FMS.rank (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.globalDefect (matrixAux_293 ω ι x) (E.st.e ι S)) (FMS.rank (E.st.e ι S)) C (FMS.valNonneg5 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [AGG.globalDefect]
    rw [← (AGG.summGtLog (d.summable _ _ hS)).tsum_add (AGG.summGtLog (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [AGG.toRealE, AGG.toRealE, AGG.toRealE, mulEqAdd_20 E S p hx hy,
      ENNReal.toReal_add (topDistinct E S hS p x) (topDistinct E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himgAux := d.ratIm (matrixAux_293 ω ι x) (E.st.e ι S) hS (injectiveMatrix_15 ω hx)
    rw [evalDistinctEq_15 E S hx] at himgAux
    have h1 := hC₁ x hx
    have h2 := cardBd11 (matrixAux_293 ω ι x)
    have h3 : FMS.rank (E.st.e ι S) * Real.log (maxAbs (matrixAux_293 ω ι x)) ≤ FMS.rank (E.st.e ι S) * (localHeight x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FMS.valNonneg5 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matZ ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matZ, Matrix.one_apply]
    have h0 : A.globalReal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [AGG.globalReal, AGG.localImInverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.globalDefect (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [AGG.primesReal (d.summable _ _ hS), matrixEq_294, AGG.primesReal2 hq, h0, zero_add, AGG.ratIm, h1,
      SMS.Sub.matEqS, ENNReal.toReal_ofReal (mul_nonneg (FMS.valNonneg5 _) (Real.log_nonneg hq1Aux)), intHt,
      max_eq_right hq1Aux]
end Arithmetic.AllDegreesForm
end
end

/- P.M00915 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 分情形证明Matrix.blockDiagonal恒等式。 -/
private lemma matrixEqCharpoly {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k =>
      (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl
open IntermediateField in
/-- 改写后证明所需的r存在。 -/
private lemma linearMapEqMinpoly_2 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have hminAux : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have hmat : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have hSumEqZero : Algebra.leftMulMatrix (pb.basis.smulTower c) x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [hmat, hSumEqZero, matrixEqCharpoly, Finset.prod_const, Finset.card_univ,
    charpoly_leftMulMatrix, hminAux]
/-- 用外延性验证LinearMap.mul恒等式。 -/
private lemma linearMapEq_28 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) =
      (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽),
    ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) =
      algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp
/-- 由整数约束推出minpoly恒等式。 -/
theorem minpolyEqFinrank_2 (P : Nat.Primes) (θ : 𝓞 𝔽) (y : AlgClosZMod P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
        y ≠ 0) :
    (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := linearMapEqMinpoly_2 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have hMLeIntermediateField : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [linearMapEq_28, hr, hMLeIntermediateField, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set smAux8 := m.map (Int.castRingHom (AlgClosZMod P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have subringEq_57 : smAux8.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, subringEq_57]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 化简后证明CharZero。 -/
private lemma charZeroAux_4 (P : Nat.Primes) : CharZero (WittField P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) →
      WittField P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h
/-- 改写后证明LinearMap.mul恒等式。 -/
private lemma linearMapEqMinpoly (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with linearMapCharpoly
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have oneLeExpExp : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, oneLeExpExp, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]
/-- 改写后证明所需的τ存在。 -/
theorem existsCharZeroFractionRing (P : Nat.Primes) (θ : 𝓞 𝔽)
    (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : WittField P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* WittField P,
        τ θ = β := by
  have := charZeroAux_4 P
  let L := FractionRing (WittField P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have hMulMemLattice_3 : aeval (algebraMap (WittField P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← linearMapEqMinpoly θ hθ, aeval_def, eval₂_map,
      Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ hMulMemLattice_3
  have hAevalEq_50 : φ θ = algebraMap (WittField P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ hMulMemLattice_3
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : WittField P, algebraMap (WittField P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (WittField P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (WittField P) L).comp (Int.castRingHom (WittField P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (WittField P) L
  refine ⟨{ toFun := g,
             map_one' := inj (by rw [hg]; simp),
             map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp),
             map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (WittField P) L (g θ) = _
  rw [hg, hAevalEq_50]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 用外延性验证两项恒等式。 -/
theorem mapNatCastCharPEq (P : Nat.Primes) (φ ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hθ : θ ∈ J) (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) (h : φ θ = ψ θ) : φ = ψ := by
  have hP : φ ((P : ℕ) : 𝓞 𝔽) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hspanA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (RingHom.mem_ker).2 hP
  rw [hJA, hprime.mul_le] at hspanA
  have hle : RingHom.ker ψ ≤ RingHom.ker φ := by
    rcases hspanA with h1 | h2
    · exact h1
    · exact absurd (h ▸ (RingHom.mem_ker).1 (h2 hθ)).symm (Ne.symm hValueNeZero_46)
  have hcomm : ∀ q : ℤ[X], φ (aeval θ q) = ψ (aeval θ q) := by
    intro q
    rw [show φ (aeval θ q) = φ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply, show ψ (aeval θ q) = ψ.toIntAlgHom (aeval θ q) from rfl,
      ← aeval_algHom_apply]
    exact congrArg (fun t => aeval t q) h
  ext x
  obtain ⟨q, hq⟩ := hgen x
  have hmem : x - aeval θ q ∈ RingHom.ker φ :=
      hle ((RingHom.mem_ker).2 (by rw [map_sub, hq, sub_self]))
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [hmem, hcomm, hq]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明该结论。 -/
theorem linearMapCharpolyMonic : NumberFieldPrimesCond_3 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJA, hRingHomBound, hθ, hValueNeZero_46, hgen⟩ := idealEqRingHom_2 P ψ hP
  obtain ⟨hr, hd⟩ := linearMapNeZero P ψ J θ hJA hRingHomBound hθ hValueNeZero_46 hgen
  obtain ⟨β, hβ, filter54⟩ := aevalEqCoeff_5 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := existsCharZeroFractionRing P θ (minpolyEqFinrank_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, mapNatCastCharPEq P _ ψ J θ hJA hθ hValueNeZero_46 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, filter54]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得基数的上界。 -/
theorem cardLeFinrank_6 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittField P)) : s.card ≤
    finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittField P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittField P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittField P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittField P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittField P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittField P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 用外延性验证s.card。 -/
theorem cardDvdIdeal (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* AlgClosZMod P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨mat953, hEvalEqZero_2⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := Ideal.Quotient.lift 𝔭 mat953 (fun a ha => hle mat953 hEvalEqZero_2 ha)
  have hInjectiveEqBy_13 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs mat953 hEvalEqZero_2]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ hInjectiveEqBy_13, map_natCast, CharP.cast_eq_zero_iff (AlgClosZMod P) (P : ℕ)]⟩
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have hNeA : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hMvPolyEq_4
    exact P.2.ne_zero hMvPolyEq_4
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr hNeA)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (AlgClosZMod P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] AlgClosZMod P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 用反证法证明Pair.rkBd为零。 -/
private lemma pairEqZero (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.rkBd ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.rkBd] using h'))
/-- 改写后证明基数的上界。 -/
theorem cardLePadicValInt (prime : NumberFieldPrimesCond_2) (P : Nat.Primes) (a : 𝓞 𝔽)
    (s : Finset (𝓞 𝔽 →+* WittField P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* WittField P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun τ => Pair.rkBd ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.rkBd] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 hWeightedHomogeneousComponent
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hWeightedHomogeneousComponent
    have hRingHomEq_7 : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2
        (pairEqZero P τ a (hs τ hτ))
    refine ⟨hRingHomEq_7, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hRingHomEq_7
    exact ha hRingHomEq_7
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have hdivAux : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣
      Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := cardDvdIdeal P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have hprodA : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ hdivAux).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm hprodA
  have hNeA : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1
      (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left hNeA
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明primesOverFinset。 -/
private lemma isDedekindDomainDvdDiscr (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p :=
    fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have hNeA : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (hNeA q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣
      differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]),
    Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm
/-- 由多项式不等式推出属于primesOverFinset。 -/
theorem isDedekindDomainLePadicValInt (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤
          2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hSpanEq
  have hp0 : p ≠ ⊥ := by simpa [hSpanEq] using P.2.ne_zero
  have hIsMaxEqIdeal : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hvalAux : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (isDedekindDomainDvdDiscr P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 hvalAux))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]
end Arithmetic.AllDegreesForm
end
end
