import Conjectures.Goldbach.AlreadSlopeTwo.MatrixLimits

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 以矩阵记录子模系的复合运算，考察秩的序关系与极限。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 比较相邻素数幂层上的滤过规则，逐级验证提升条件。 -/

section -- P.M74341
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}
section monotoneL
variable {X X' : smSMon A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}
/-- 给出 single2 的逐点定义。 -/ def single2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i
omit [Fintype ρ] in
/-- 利用外延性证明积的等式。 -/ theorem singleEqEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : single2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [single2, Matrix.mul_apply]
omit [Fintype ρ] in
/-- 化简后得到关于矩阵的断言。 -/ theorem MatrixFilterCond.single2 (h : MatrixFilterCond a X' t' X t) (v : ρ → ℤ) : MatrixFilterCond a X' (single2 v t') X (single2 v t) := by
  simpa only [singleEqEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)
/-- 化简后得到 FilterExpCond σ a (single2 v t)。 -/ theorem FilterExpCond.single2 (h : FilterExpCond σ a t) (v : ρ → ℤ) : FilterExpCond σ a (single2 v t) := by
  simpa only [singleEqEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h
/-- 改写后证明矩阵的等式。 -/ theorem topSingleEq (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (single2 (X := smSMon.top A σ Unit) v (matrixAux_241 σ Unit φ)) (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleEqEqMul, arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul]
/-- 利用外延性证明关于矩阵的断言。 -/ theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCond a (smSMon.top A σ Unit)
    (single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)) X s) :
    MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X s := by
  let col (j : ρ) := single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCond 0 (smSMon.top A σ ρ) (fun J => col j J * selA ℚ fun _ : Unit => j) (smSMon.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arActE, arAct7]⟩
  have sum := MatrixFilterCond.mprA Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, single2, matrixAux_241, selA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
end monotoneL
variable {X : κ → smSMon A σ} {X' : κ' → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}
/-- 给出 evalEqZero_3 的逐点定义。 -/
def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := detNeZero2 fun i => single2 (v · i) (t i)
/-- 用smSMon.matGt2定义 matrixGtTop。 -/ abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → smSMon A σ) : smSMon A σ := (smSMon.matGt2 X).xGtCols (smSMon.top A σ ρ)
/-- 给出 subA 的逐点定义。 -/ def subA (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixAux_241 σ ρ φ J)
/-- 逐步推得x的等价条件。 -/ theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 := (and_iff_left (xMemSub _)).trans smSMon.matrixGtIff
/-- 证明关于矩阵的断言。 -/ theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.matGt2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt _ (smSMon.top A σ ρ) _ _
/-- 证明关于矩阵的断言。 -/ theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt_2 _ (smSMon.top A σ ρ) _ _
/-- 逐步推得关于矩阵的断言。 -/ theorem singleEq_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCond 0 (X i) (single2 (v · i) (t i)) (matrixGtTop ρ X) (subA φ v t) :=
  (MatrixFilterCond.mvPId12 X (fun i => single2 (v · i) (t i)) i).trans (matrixGt_43 φ v)
/-- 证明 PowModel (matrixGtTop ρ X) (subA φ v t)。 -/
theorem fullAux_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : PowModel (matrixGtTop ρ X) (subA φ v t) := (topMatrix_4 φ v).smMem2 (fullTop φ)
/-- 证明关于矩阵的断言。 -/ theorem matGt10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : smSMon A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCond a (X i) (single2 (v · i) (t i)) Y s) (h' : MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) Y s) :
    MatrixFilterCond a (matrixGtTop ρ X) (subA φ v t) Y s := (MatrixFilterCond.matGt2 h).xGtCols h'
/-- 用线性估计证明关于矩阵的断言。 -/ theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCond σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ v t) (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) :=
  matGt10 (fun i => ((h i).single2 _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))
/-- 分情况证明关于矩阵的断言。 -/ theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCond a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCond a (matrixGtTop ρ X') (subA φ' (v * q) t') (matrixGtTop ρ X) (subA φ v t) := by
  refine matGt10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCond a (X' i') (fun J => (q i i' : ℚ) • single2 (v · i) (t' i') J) (matrixGtTop ρ X) (subA φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCond.aevalIff
    · have := (MatrixFilterCond.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).single2 (v · i))
      rw [zero_add] at this
      exact this.trans (singleEq_46 φ v i)
  convert MatrixFilterCond.mprA Finset.univ term using 2 with J
  ext j k
  simp [single2, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]
/-- 逐步推得矩阵的等式。 -/ theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCond 0 (X (.inr j)) (t (.inr j)) (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) ∧
    MatrixFilterCond 0 (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) := by
  refine ⟨matGt10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)), matGt10 (fun i => singleEq_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).single2 _).trans (singleEq_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleEq_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).single2 _).trans (topSingleEq _ φ)).trans (topMatrix_4 φ v)
/-- 利用外延性证明关于积的断言。 -/ theorem filterCondIntegralEq (d : ArakDeg A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) : FilterCond_4 σ (intE d (matrixGtTop ρ X) (subA φ (p * v) t)) (intE d (matrixGtTop ρ X) (subA φ v t)) := by
  have le : MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ (p * v) t) (matrixGtTop ρ X) fun J => matZ ℚ p * subA φ v t J := by
    refine matGt10 (fun i => .trans (.ofeqA fun J => ?_) ((singleEq_46 φ v i).mul fun _ => matZ ℚ p))
      (.trans ⟨_, pGt (matZ ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => matZ ℚ p))
    · ext j k
      simp [single2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matZ ℚ p * matZ ℚ p' = 1 := by
        rw [matZ, matZ, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul, arAct4, this, arEqEval]
  have isUnitSubring : (matZ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralEq_7 d (fullAux_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullAux_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJA
  rw [intE, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [intE] using hJA
/-- 逐步推得intE的等式。 -/ theorem integralEqEq_16 (d : ArakDeg A) {X : κ ⊕ κ' → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) : intE d (matrixGtTop (ρ ⊕ ρ') X) (subA φ (fromBlocks v w 0 v') t) J =
      intE d ((matrixGtTop ρ fun i => X (.inl i)).xGtCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subA φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subA φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submodSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (smSMon.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (dirIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subA, evalEqZero_3, detNeZero2, single2, matrixEq_384]
end WordFromColsTheory
end APF
end
end

section -- P.M12190
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 证明 expAux_19 u ϑ 为正。 -/ theorem valuePos_42 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := WordFromColsTheory.expPos_2 u ϑ
/-- 给出 |Real.log (expAux_19 u ϑ) - ϑ * u| 的上界。 -/ theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ
/-- 将 m、S 等组织成一组数据。 -/ structure SubMatrixWordWordData (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.StepGen (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))
namespace SubMatrixWordWordData
open AGG WordFromColsTheory
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 要求存在满足指数函数条件的 g。 -/ def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))) ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SMS.Sub.comap (l'.t J - l.t J * g J) ⊥
/-- 化简后得到有限类型的基数的等式。 -/ private theorem cardGt2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SmSmH2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordFromColsTheory.SmSmH2] using l.rank
/-- 给出 eval2 的逐点定义。 -/ private abbrev eval2 (l : SubMatrixWordWordData A σ) : smSMon A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt2⟩
/-- 给出 Le l' l 的充要条件。 -/ private theorem aevalEqIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCond 0 l'.eval2 l'.t l.eval2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCond, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SMS.Sub.comapSmIff]
  simp only [SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
/-- 选取 c 使 FilterExpCond σ c l.t。 -/
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCond σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound
/-- 证明 Le l l。 -/ theorem Le.reflA (l : SubMatrixWordWordData A σ) : Le l l := aevalEqIff_2.2 (.reflA _ _)
/-- 逐步推得 Le l₁ l₃。 -/ theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalEqIff_2.2 ((aevalEqIff_2.1 h).trans (aevalEqIff_2.1 h'))
/-- 为类型推断提供 Preorder 实例。 -/ instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflA
  le_trans _ _ _ := Le.trans
/-- 构造满足指数函数条件的 c。 -/ theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLog2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) := h.imp fun _ hc => hc.mono fun _ hJA k _ => hJA k _
/-- 给出 srMap 的逐点定义。 -/ def srMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.StepGen (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSp (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => sub16 _ (word J), rank, existsFilterSubmatrix norm⟩
/-- 选取 c 使 (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J。 -/ theorem filterLeMul2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
/-- 构造满足指数函数条件的 c。 -/ theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
/-- 给出 midFldGt 的逐点定义。 -/ def midFldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : SubMatrixWordWordData A σ :=
  srMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul2 σ) (existsFilterMatrix σ)
/-- 以 midFldGt (fun _ => ⊤) fun _ => sub24 定义此量。 -/ def o : SubMatrixWordWordData A σ := midFldGt (fun _ => ⊤) fun _ => sub24
/-- 构造满足指数函数条件的 c。 -/ theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (expAux_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) := let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
/-- 给出 mvPPoly2 的逐点定义。 -/ def mvPPoly2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expAux_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
/-- 给出 valStrictBd 的逐点定义。 -/ def valStrictBd (g : ℕ → renamingGroup MAI) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
/-- 要求存在 φ 使 mvPPoly2 (-φ) o ≤ l。 -/ def WordCond (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPPoly2 (-φ) o ≤ l
/-- 逐步推得关于矩阵的断言。 -/ private theorem aevalEqTop_2 (φ : ℝ) :
    MatrixFilterCond 0 (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SMS.Sub.xMemSub _, by
    rw [arithmeticActionEq_34]
    exact (actE _ _ x).trans (congrArg _ ((arAct18 _ _ _ x).trans (arEqEval _)))⟩
/-- 逐步推得关于矩阵的断言。 -/ private theorem topAevalEq (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SMS.Sub.xMemSub _, arAct10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithmeticActionEq_34]
      refine ((actE _ _ _).trans (congrArg _ ((arAct18 _ _ _ _).trans ?_))).symm
      exact arEqEval (R := ℚ) x⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
/-- 根据条件分段定义 sub87。 -/ def sub87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  dirSp (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
/-- 给出 matrixAux_418 的逐点定义。 -/ def matrixAux_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ := Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expAux_19 (σ.u J) (-φ) • 1)
variable (d : ArakDeg A)
/-- 给出 r 的逐点定义。 -/ def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J
/-- 证明 A.StepGen (sub87 ρ l J)。 -/ theorem wordAux_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (sub87 ρ l J) :=
  smsSubmodules (smsSub fun i => comapSmSub _ ((l i).word J)) sub24
/-- 给出 integralEqAevalEq 的逐点定义。 -/ private abbrev integralEqAevalEq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  intE d (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)
/-- 利用外延性证明左端表达式等于 integralEqAevalEq d φ v l J。 -/ private theorem matrixEq_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) = integralEqAevalEq d φ v l J := by
  have : sub87 ρ l J = (matrixGtTop ρ fun i => (l i).eval2).S J := by
    refine congrArg (dirSp · ⊤) (iInf_congr fun i => congrArg (SMS.Sub.comap · _) ?_)
    ext a p
    simp [selA]
  rw [this]
  rfl
/-- 逐步推得极限的等式。 -/ private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralEqAevalEq d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixEq_554]
  exact tendstoGtIntegralEq_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
/-- 给出 r d φ' v' l' 的上界。 -/ private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCond a (matrixGtTop ρ fun i => (l' i).eval2) (subA φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)) : r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBd d (fullAux_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]
/-- 化简后得到极限的等式。 -/ theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixEq_554] using tendstoGtCard_2 d φ v l
/-- 求出 r d φ v (fun i => valStrictBd g (l i)) 的等价表达式。 -/
theorem actAppGt (g : ℕ → renamingGroup MAI) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valStrictBd g (l i)) = r d φ v l := by
  have sub : ∀ J, sub87 ρ (fun i => valStrictBd g (l i)) J = (A.act.hom (g J)).app _ (sub87 ρ l J) := fun J => by
    rw [sub87, sub87, SMS.Hom.app9, SMS.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (dirSp · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actEq_9 (g J) (wordAux_4 l J) _
end Family
/-- 化简后得到极限的等式。 -/ theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SmSmH2.filterCondGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJA using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valNonneg22 _)) hJA
/-- 证明关于矩阵的断言。 -/ private theorem aevalEq_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond ϑ (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t l.eval2 l.t :=
  .squareAlt (X := l.eval2) (expGt_9 σ ϑ) fun _ => rfl
/-- 证明关于矩阵的断言。 -/ private theorem aevalEq_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond (-ϑ) l.eval2 l.t (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t :=
  .squareAlt (X := l.eval2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm
variable (d : ArakDeg A)
/-- 证明关于矩阵的断言。 -/ theorem monotone6 (ϑ : ℝ) : Monotone (mvPPoly2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalEqIff_2.2 ((aevalEqIff_2.1 h).smul _)
/-- 用线性估计证明和的比较关系。 -/
theorem addBd27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) ≤ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) :=
  ⟨aevalEqIff_2.2 ((((aevalEq_293 sumSubtypeAddSumSubtype _).trans' (aevalEq_293 ϑ l)).trans' (aevalEq_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalEqIff_2.2 ((((aevalEq_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalEq_413 ϑ l)).trans' (aevalEq_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
/-- 证明 mvPPoly2 0 l ≤ l。 -/ theorem lBd (l : SubMatrixWordWordData A σ) : mvPPoly2 0 l ≤ l := aevalEqIff_2.2 (aevalEq_293 0 l)
/-- 证明 l ≤ mvPPoly2 ϑ l。 -/
theorem lBd2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPPoly2 ϑ l := aevalEqIff_2.2 ((aevalEq_413 ϑ l).mono (neg_nonpos.2 h))
/-- 用线性估计证明 r d φ v l = 0。 -/ private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCond σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBd d (fullTop φ) (tendstoGtIntegralEq_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).eval2) v h (neg_neg φ).le).limBd d (fullAux_3 φ v) lim
    (tendstoGtIntegralEq_2 d _)
  linarith
/-- 证明 r d φ v l = 0。 -/ theorem valEqZero86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
/-- 用线性估计证明左端表达式等于 r d φ v l + Fintype.card ρ * (φ' - φ)。 -/
theorem matEqCard3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).eval2)
    (t := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).t) h v (fun _ => aevalEqTop_2 φ) fun _ => topAevalEq φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
/-- 求出 r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) 的等价表达式。 -/
theorem subE32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' := fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPPoly2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPPoly2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
/-- 利用外延性证明左端表达式等于 r d φ v l + r d φ v' l'。 -/ theorem matEqAdd7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralEqAevalEq d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J := by
    intro J
    refine (integralEqEq_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.ratDefect _) ?_)
      (d.matEqAdd5 (smSMon.word _ J) (smSMon.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
/-- 化简后得到 r d φ (v * q) l' ≤ r d φ v l。 -/
theorem mulBd37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalEqIff_2.1 (h i i' hq)) (sub_self φ).le)
/-- 给出 r d φ v l + r d φ v' l' 的上界。 -/ theorem addLeMat3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triA : FilterCond_4 σ (fun J => integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J)
      (integralEqAevalEq d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralEqAevalEq, integralEqAevalEq, integralEqAevalEq, funext (integralEqEq_16 d _ φ v w v')]
    exact integralEqGt d _ (fullAux_3 φ v) (fullAux_3 φ v')
  have := triA.limBd (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
/-- 用反证法证明 r d φ (p * v) l ≤ r d φ v l。 -/ theorem mulBd36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubMatrixWordWordData A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i := fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMat3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBd37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterCondIntegralEq d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBd
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBd37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matEqAdd7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valEqZero86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
/-- 证明极限的等式。 -/ theorem tendstoGtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm
/-- 给出 liEqInl 的逐点定义。 -/ def liEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreShift (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPPoly2
  monotone6 := monotone6
  addBd27 := addBd27
  lBd := lBd
  lBd2 := lBd2
  r φ := fun v l => r d φ v l
  valEqZero86 := valEqZero86 d
  matEqCard3 := matEqCard3 d
  subE32 := subE32 d
  matEqAdd7 := matEqAdd7 d
  mulBd37 := mulBd37 d
  mulBd36 := mulBd36 d
  addLeMat3 := addLeMat3 d
  tendstoGtBot := tendstoGtBot d
variable {d} (R : (liEqInl d σ).Real)
/-- 选取 a 使 a.app g (R.U l) = R.U (valStrictBd g l)。 -/
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MAI), ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l) := by
  refine R.subEqApp valStrictBd (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valStrictBd, Pi.one_apply, A.act.one]
  · simp only [valStrictBd, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [liEqInl, valStrictBd, o, midFldGt, srMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
/-- 选取 φ 使 mvPPoly2 (-φ) o ≤ l。 -/ private theorem WordCond.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∃ φ, mvPPoly2 (-φ) o ≤ l ∧ MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) l.eval2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalEq φ).trans (aevalEqIff_2.1 hφ)⟩
/-- 证明 ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤。 -/ theorem WordCond.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ := let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.smMem2 (fullTop φ)
/-- 利用外延性证明 R.U l ∈ R.C.L Unit 等条件。 -/ theorem WordCond.U {l : SubMatrixWordWordData A σ} (h : l.WordCond) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemEq : R.C.o ∈ R.C.C Unit := R.unitA ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPPoly2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitA]
    exact (R.hEq6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o := hWord_2 (-c) ▸ R.mono (aevalEqIff_2.2 ((hc.topMatrix (X := l.eval2)).trans (topAevalEq (-c))))
  have shift13 : R.C.subA φ (R.U l) = R.U l := by rwa [CSys.subA, CSys.nId, sup_eq_left]
  refine ⟨shift13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (CSys.subNonnegLe (le_max_left _ _) hMemEq).trans low,
    high.trans (CSys.subNonnegLe (neg_le_neg (le_max_right _ _)) hMemEq)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SMS.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SMS.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SMS.Sub.matEqS (R.U l)
  have one : ∀ J, single2 (X := l.eval2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [single2, v]
  have up := (MatrixFilterCond.ofeqA fun J => (one J).symm).trans
    (singleEq_46 (X := fun _ => l.eval2) (t := fun _ => l.t) φ v ())
  have down := matGt10 (X := fun _ => l.eval2) (t := fun _ => l.t) (v := v) (fun _ => .ofeqA one) floor
  rw [← shift13, ← span, R.value]
  exact tendstoGt_13 (down.integralEq_7 d (fullAux_3 φ v)) (up.integralEq_7 d (floor.smMem2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)
end SubMatrixWordWordData
end APF
end
end

section -- P.M14304
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 证明 σ.u J 为正。 -/ theorem UltrafilterFilterAtTopExpNonnegData.atTopA (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 逐点验证 x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1。 -/ theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arEqSum, reindexMat, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩
/-- 利用外延性证明 d.ratDefect S' t' = d.ratDefect S t。 -/ theorem submodSystemSubEq (d : ArakDeg A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.StepGen S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) : d.ratDefect S' t' = d.ratDefect S t := by
  have h₁ : S' = reindexSp e S := SMS.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl κ) hS]
/-- 要求 APF.arAct A.M.W g x ∈ S.1 等条件。 -/ def NullH (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop := ∀ x ∈ S'.1, APF.arAct A.M.W g x ∈ S.1 ∧ APF.arAct A.M.W t' x = APF.arAct A.M.W t (APF.arAct A.M.W g x)
variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}
/-- 改写后证明积的等价条件。 -/ theorem nullCondIffSub {g : Matrix ι ι' ℚ} : NullH g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SMS.Sub.comap (t' - t * g) ⊥ := by
  rw [SMS.Sub.comapSmIff]
  simp only [NullH, SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
/-- 逐点验证NullH的等价条件。 -/ theorem nullCondIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullH g (reindexSp e S') (t'.submatrix id e.symm) S t ↔ NullH (g.submatrix id e) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx
/-- 化简后得到NullH的等价条件。 -/ theorem nullCondIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullH g S' t' (reindexSp e S) (t.submatrix id e.symm) ↔ NullH (g.submatrix e id) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm
section BelowA
variable {ι ι' κ κ' : ℕ → Type}
/-- 要求满足 StepLog2 (g J) (Real.exp (ε * σ.u J))。 -/ def MatDer (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))
/-- 证明 MatDer σ g。 -/ theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatDer σ g := by
  intro ε hε
  filter_upwards [σ.atTopA] with J hJA k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))
/-- 分情况证明 MatDer σ fun J => selA ℚ (f J)。 -/ theorem selGt (f : ∀ J, ι J → ι' J) : MatDer σ fun J => selA ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selA; split_ifs <;> simp
/-- 化简后得到矩阵的等式。 -/ theorem matrixGt_11 : MatDer σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp
/-- 化简后得到 MatDer σ fun J => -g J。 -/ theorem MatDer.exAlgClos {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) : MatDer σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJA k i => by simpa using hJA k i
/-- 证明矩阵的等式。 -/ theorem MatDer.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatDer σ g)
    (h' : MatDer σ g') : MatDer σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJA hJ' k i
  cases k with
  | inl k => exact hJA k i
  | inr k => exact hJ' k i
/-- 证明MatDer的等式。 -/ theorem MatDer.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatDer σ fun J => (g J).submatrix (f J) (f' J) := fun ε hε => (h ε hε).mono fun _ hJA _ _ => hJA _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]
/-- 要求存在 g 使 Matrix (ι J) (ι' J) ℚ, MatDer σ g。 -/
def BelowA (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop := ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatDer σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullH (g J) (S' J) (t' J) (S J) (t J)
/-- 化简后得到 l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t。 -/ theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t := by
  simp only [BelowA, nullCondIffSub]
  rfl
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)} {t : ∀ J, Matrix Unit (ι J) ℚ}
/-- 化简后得到BelowA的等价条件。 -/ theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowA σ (fun J => reindexSp (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullCondIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJA => (nullCondIff_2 (e J)).2 ?_⟩
    simpa using hJA
/-- 化简后得到BelowA的等价条件。 -/ theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowA σ S' t' (fun J => reindexSp (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullCondIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJA => (nullCondIff_3 (e J)).2 ?_⟩
    simpa using hJA
/-- 逐步推得srMap的等价条件。 -/ theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : srMap S t w r n ≤ l ↔ BelowA σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)
/-- 逐步推得l的等价条件。 -/ theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ srMap S t w r n ↔ BelowA σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)
/-- 逐步推得矩阵的等价条件。 -/ theorem belowIff_4 {w r n w' r' n'} : (srMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ srMap S t w r n ↔ BelowA σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)
/-- 逐步推得mvPPoly2的等价条件。 -/ theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPPoly2 (-φ) o ≤ l ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) l.S l.t := belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expAux_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)
/-- 逐步推得矩阵的等价条件。 -/ theorem belowIff_2 {φ : ℝ} {w r n} : mvPPoly2 (-φ) o ≤ (srMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) S t := belowIff.trans (belowIff_9 _)
/-- 证明左端表达式等于 d.ratDefect (S J) (t J)。 -/ theorem equivFinEquivEq (d : ArakDeg A) {w r n} (J : ℕ) :
    d.ratDefect ((srMap S t w r n : SubMatrixWordWordData A σ).S J) ((srMap S t w r n : SubMatrixWordWordData A σ).t J) = d.ratDefect (S J) (t J) :=
  d.submatId6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowA
section Window
variable {κ : Type} [Fintype κ]
/-- 逐点验证x的等价条件。 -/ theorem inlIff4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (sub87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [sub87, SMS.Sub.dirIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SMS.Sub.xMemSub _)]
  refine (SMS.Sub.infIff (M := A.M.toSMS)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SMS.Sub.sysActIff.trans ?_
  congr! 1
  funext a
  simp [APF.arAct]
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明极限的等式。 -/ theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SMS.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) = Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SMS.Sub.matEqS (R.U (l i)) ▸ congrArg (SMS.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submodSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordAux_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff4, SMS.Sub.dirIffInl, and_iff_left (SMS.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixAux_418, ht, Matrix.fromCols]
/-- 逐点验证极限的等式。 -/ theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U (srMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => srMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm
/-- 改写后证明极限的等式。 -/ theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (dirSp (dirSp (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => dirSp (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window
end SubMatrixWordWordData
end APF
end
end

section -- P.M06998
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 分情况证明 expAux_19 u (-φ) ≤ 1。 -/ theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expAux_19 u (-φ) ≤ 1 := by
  unfold expAux_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
/-- 证明 (fun J => c / σ.u J) σ.𝒰 (𝓝 0) 的沿滤子的收敛性。 -/
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_6 (σ : UltrafilterFilterAtTopExpNonnegData) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoGtHyperfilter.const_div_atTop c
/-- 利用单调性证明 (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) 的沿滤子的收敛性。 -/
theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_31 (σ : UltrafilterFilterAtTopExpNonnegData) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendstoGt_6 c))
  filter_upwards [h, σ.atTopA] with J hJA pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr
/-- 证明对数的等式。 -/ theorem UltrafilterFilterAtTopExpNonnegData.tendstoGtLog_10 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendstoGt_31 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.atTopA.mono fun J hJA => logBound_154 hJA.le ϑ)
  filter_upwards [σ.atTopA] with J hJA using (mul_div_cancel_right₀ _ hJA.ne').symm
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 以 3 * lamBinEnt 3 为上界。 -/ theorem subMatrix_3 (d : ArakDeg A) {S : A.M.Sub Unit} (hS : A.StepGen S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FMS.rank S) * Real.log n| ≤ 3 * lamBinEnt 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have intE : ∀ {U : A.M.Sub Unit}, A.StepGen U → d.ratDefect U (n • (1 : Matrix Unit Unit ℚ)) = FMS.rank U * Real.log n :=
    fun hU => by rw [d.add31 hU _ h₀.ne', d.matEqZero11 hU, SMS.Sub.matEqS, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.ratDefect (dirSp (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    submodSystemSubEq d (Equiv.sumComm _ _) (smsSubmodules sub24 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.matLeCard2 (t := n • (1 : Matrix Unit Unit ℚ)) sub24
    (by rw [SMS.Sub.smulSmulEq unit, SMS.Sub.matEqS]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ArakDeg.suppGtLog, top_inf_eq, SMS.Sub.comapSm6 unit, SMS.Sub.comapIffVal4, intE hS, intE sub24, ← swap] at key
  have mass : FMS.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring
/-- 给出 (midFldGt S h : SubMatrixWordWordData A σ) 的上界。 -/ theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (le : ∀ J, S J ≤ S' J) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ midFldGt S' h' := belowIff_4.2 ⟨fun _ => selA ℚ id, selGt _, .of_forall fun J x hx => by
    rw [arAct7]
    exact ⟨le J hx, rfl⟩⟩
/-- 给出 (midFldGt S h : SubMatrixWordWordData A σ) 的上界。 -/
theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : (midFldGt S h : SubMatrixWordWordData A σ) ≤ o := selOfForallLe h _ fun _ => le_top
/-- 改写后证明极限的等式。 -/ theorem tendstoGt9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FMS.rank (S J))) := tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FMS.valNonneg5 _), ← A.mass]
    exact FMS.powSucc le_top)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明 R.U (midFldGt S h) ≤ R.C.o.pow Unit。 -/
theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.U (midFldGt S h) ≤ R.C.o.pow Unit := by
  rw [CSys.nId, ← R.unitA]
  exact R.mono (oBound h)
/-- 逐步推得秩的等式。 -/ theorem mulEq_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (midFldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FMS.rank (S J) := by
  have lim := σ.tendstoGt_31 (a := (1 - ultralimit σ.𝒰 fun J => FMS.rank (S J)) * -φ) ?_
    (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 (σ.u J) (-φ)) (oneBound_193 _ hφ))
  · have intE := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (w := h) (r := filterLeMul2 σ) (n := existsFilterMatrix σ)) lim
    have hPrimrecSuccEqZero_10 := R.C.pow_mem Unit
    rw [CSys.normLeN, ← MSys.relE, CSys.relEqIntegralEq (R.C.sup_scale_mem_L φ _ (R.mem _))
      (CSys.hSTendstoMem φ hPrimrecSuccEqZero_10) le_sup_right, CSys.intE6 φ hPrimrecSuccEqZero_10, LatSys.intEqZero]
    refine (congrArg (· - _) intE).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendstoGt9 S)).mul (σ.tendstoGtLog_10 (-φ))
/-- 逐步推得秩的等式。 -/ theorem mulEqZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    R.C.locRank (R.U (midFldGt S h)) = ultralimit σ.𝒰 fun J => FMS.rank (S J) := (mulEq_497 R h zero_le_one).trans (one_mul _)
/-- 改写后证明 R.C.IsPure (R.U (midFldGt S h))。 -/ theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.C.IsPure (R.U (midFldGt S h)) :=
  (CSys.mul63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulEq_497 R h hφ, mulEqZeroLeOneGt]
/-- 改写后证明左端表达式等于 R.U (midFldGt S h)。 -/ theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (midFldGt (fun J => S J ⊓ S' J) fun J => smsInf (h J) (h' J)) = R.U (midFldGt S h) := by
  refine (closedMem_2 R _).sId3 (closedMem_2 R h) (R.mono (selOfForallLe _ _ fun _ => inf_le_left)) ?_
  rw [mulEqZeroLeOneGt, mulEqZeroLeOneGt]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt9 S).sub (tendstoGt9 fun J => S J ⊓ S' J)) e)).le
end SubMatrixWordWordData
end APF
end
end

section -- P.M37816
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
/-- 构造满足有限类型的基数条件的 c。 -/ theorem filterLeMul_4 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith
/-- 构造满足指数函数条件的 c。 -/ theorem existsFilterMatrix_2 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopA] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)
/-- 构造满足指数函数条件的 c。 -/ theorem existsFilterMatrix_3 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i
/-- 给出 xGtCols 的逐点定义。 -/ def xGtCols (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (fun J => dirSp (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => smsSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')
/-- 用矩阵定义 subAux_158。 -/ def subAux_158 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  dirSp (l.S J) (l'.S J) ⊓ SMS.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥
/-- 改写后证明和的等价条件。 -/ theorem inlIff_5 {l l' : SubMatrixWordWordData A σ} {J : ℕ} {x} : x ∈ (subAux_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧ APF.arAct A.M.W (l.t J) (x ∘ .inl) + APF.arAct A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subAux_158, SMS.Sub.iffIff, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6]
  rfl
/-- 证明 A.StepGen (subAux_158 l l' J)。 -/ theorem wordAux_5 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (subAux_158 l l' J) :=
  smsInf (smsSubmodules (l.word J) (l'.word J)) (comapSmSub _ sub21)
/-- 给出 cellLeExp 的逐点定义。 -/ def cellLeExp (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  srMap (subAux_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordAux_5 l l') (filterLeMul_4 l l') (existsFilterMatrix_3 l l')
/-- 改写后证明 l ≤ xGtCols l l'。 -/ theorem lBound_4 (l l' : SubMatrixWordWordData A σ) : l ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, (selGt fun _ => id).matrixGt_20 matrixGt_11, .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩
/-- 改写后证明 l' ≤ xGtCols l l'。 -/ theorem belowIffMatrixGtLe (l l' : SubMatrixWordWordData A σ) : l' ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, matrixGt_11.matrixGt_20 (selGt fun _ => id), .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩
/-- 改写后证明 cellLeExp l l' ≤ l。 -/ theorem lBound_13 (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l :=
  belowIff_3.2 ⟨_, (selGt fun _ => .inl).exAlgClos, .of_forall fun J x hx => by
    rw [arAct11, arAct7, arAct6, arEqZero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (inlIff_5.1 hx).1.1, eq_neg_of_add_eq_zero_right (inlIff_5.1 hx).2⟩⟩
/-- 改写后证明 cellLeExp l l' ≤ l'。 -/ theorem belowIffSelGtLe (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l' :=
  belowIff_3.2 ⟨_, selGt fun _ => .inr, .of_forall fun J x hx => by
    rw [arAct7, arAct6, arEqZero, zero_add]
    exact ⟨(inlIff_5.1 hx).1.2, rfl⟩⟩
/-- 逐步推得条件 l'.WordCond。 -/ theorem WordCond.mono {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (le : l ≤ l') : l'.WordCond :=
  h.imp fun _ hφ => hφ.trans le
/-- 改写后证明 (o : SubMatrixWordWordData A σ).WordCond。 -/ theorem negZeroLBound : (o : SubMatrixWordWordData A σ).WordCond := ⟨0, by rw [neg_zero]; exact lBd o⟩
/-- 给出 mvPPoly2 ϑ l 的上界。 -/
theorem lBoundSubNonnegLe (l : SubMatrixWordWordData A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPPoly2 ϑ l ≤ mvPPoly2 sumSubtypeAddSumSubtype l :=
  (lBd2 (sumSubtypeAddSumSubtype - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (addBd27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1)
/-- 逐步推得 (cellLeExp l l').WordCond。 -/
theorem WordCond.cellLeExp {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : (cellLeExp l l').WordCond := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2 ⟨_, hg.exAlgClos.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arEqElim, arAct11, inlIff_5, arAct6, arEqZero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩
/-- 利用外延性证明矩阵的等式。 -/ theorem submodSystemEqMatrix_3 (d : ArakDeg A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) (hS' : A.StepGen S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) : d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.ratDefect S t + d.ratDefect S' t' - d.ratDefect (dirSp S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have arithmeticActionEq_36 : ∀ x, APF.arAct A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arAct6, arEqZero, arEqEval, zero_add]
  have wK : A.StepGen K := smsInf (smsSubmodules hS hS') (comapSmSub _ sub21)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have gEqInl : (K.map pr : A.M.Sub ι') = S' := by
    refine SMS.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, arithmeticActionEq_36]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -APF.arAct A.M.W t' y ∈ (S.map t).1 := ht ▸ SMS.Sub.xMemSub _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 ?_)⟩, arithmeticActionEq_36 _⟩
      rw [arAct6]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SMS.Sub.comap (t' * pr) ⊥ = dirSp (S ⊓ SMS.Sub.comap t ⊥) (S' ⊓ SMS.Sub.comap t' ⊥) := by
    refine SMS.Sub.ext fun x => ?_
    simp only [hK, SMS.Sub.iffIff, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6, arActE, arithmeticActionEq_36]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩, fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.StepGen X → A.StepGen X' → d.ratDefect (dirSp X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matEqSubmSys hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.valEqZero62 hX (by simp), d.valEqZero62 (smsSubmodules hX hX') (by simp), SMS.Sub.comapEqTop, inf_top_eq] at this
    linarith
  have h₁ := d.matEqSubmSys hS hS' t t' (ht ▸ le_top)
  have h₂ := d.smsEqSub2 wK t' pr
  rw [ker, zero (smsInf hS (comapSmSub _ sub21)) (smsInf hS' (comapSmSub _ sub21)), gEqInl, mul] at h₂
  linarith
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 由双向不等式得到 R.U (xGtCols l l') = R.U l ⊔ R.U l'。 -/ theorem supLeMonoEq (l l' : SubMatrixWordWordData A σ) : R.U (xGtCols l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (xGtCols l l') := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (CSys.sBd (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.subA φ (R.U (xGtCols l l'))) ?_)
  have intE : _ = R.C.toLatSys.logIdx (R.C.subA φ (R.U (xGtCols l l'))) := tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ)
  exact congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_scale_mem_L φ _ mem⟩) (b := ⟨_, R.C.sup_scale_mem_L φ _ (R.mem _)⟩) (sup_le_sup_right le _) intE.ge)
/-- 逐步推得 R.U (cellLeExp l l') = R.U l ⊓ R.U l'。 -/
theorem leInfMonoEq {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) : R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  have le : R.U (cellLeExp l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hMonoLBound⟩ := (h.mono (lBound_4 l l')).U R
  obtain ⟨hWord_4, -, colEqInl⟩ := (h.cellLeExp h').U R
  have intE := tendsto_nhds_unique colEqInl (((lim.add lim').sub hMonoLBound).congr' ?_)
  · have cNePow := LatSys.add78 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [supLeMonoEq] at intE
    refine congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
      (a := ⟨_, hWord_4⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' cNePow).le.trans intE.ge
  · filter_upwards [h.subEqTop_9] with J hJA
    rw [cellLeExp, xGtCols, equivFinEquivEq, equivFinEquivEq, subAux_158, submodSystemEqMatrix_3 d (l.word J) (l'.word J) _ hJA, sub_div, add_div]
/-- 逐步推得 valStrictBd g l ≤ valStrictBd g l'。 -/
theorem monoActLe (g : ℕ → renamingGroup MAI) {l l' : SubMatrixWordWordData A σ} (h : l ≤ l') : valStrictBd g l ≤ valStrictBd g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJA => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJA.1)
  · refine ((A.act.hom (g J)).mono hJA.2).trans_eq ?_
    rw [SMS.Hom.app_comap, SMS.Hom.appEqBot]
    rfl
/-- 逐点验证矩阵的等式。 -/ theorem actEq_7 (g : ℕ → renamingGroup MAI) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    (valStrictBd g (midFldGt S h) : SubMatrixWordWordData A σ) = midFldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valStrictBd, midFldGt, srMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _
/-- 改写后证明矩阵的等式。 -/ theorem oEq (g : ℕ → renamingGroup MAI) : (valStrictBd g o : SubMatrixWordWordData A σ) = o := by
  rw [o, actEq_7]
  simp only [SMS.Hom.appEqTop]
end SubMatrixWordWordData
end APF
end
end

section -- P.M38286
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 证明 R.C.IsPure (R.U (midFldGt S h)) 等条件。 -/ theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) :
    R.C.IsPure (R.U (midFldGt S h)) ∧ Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (R.C.locRank (R.U (midFldGt S h)))) :=
  ⟨closedMem_2 R h, mulEqZeroLeOneGt R h ▸ tendstoGt9 S⟩
/-- 逐步推得 R.U (midFldGt S h) ≤ R.U (midFldGt S' h')。 -/ theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (midFldGt S h) ≤ R.U (midFldGt S' h') :=
  (closedMemMonoGt R h h' e).ge.trans (R.mono (selOfForallLe _ _ fun _ => inf_le_right))
/-- 选取 l'' 使 l''.WordCond。 -/ theorem lId3 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (l' : SubMatrixWordWordData A σ) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊔ R.U l' := ⟨xGtCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
/-- 选取 l'' 使 l''.WordCond。 -/ theorem valEqS {l l' : SubMatrixWordWordData A σ} (h : l.WordCond) (h' : l'.WordCond) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCond ∧ R.U l'' = R.U l ⊓ R.U l' := ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
/-- 逐步推得 (mvPPoly2 ϑ l).WordCond。 -/ theorem WordCond.mvPPoly2 {l : SubMatrixWordWordData A σ} (h : l.WordCond) (ϑ : ℝ) : (mvPPoly2 ϑ l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (lBoundSubNonnegLe o (by linarith)).trans ((addBd27 (-φ) ϑ o).2.trans (monotone6 ϑ hφ))⟩
/-- 证明 (valStrictBd g l).WordCond。 -/
theorem WordCond.valStrictBd {l : SubMatrixWordWordData A σ} (h : l.WordCond) (g : ℕ → renamingGroup MAI) : (valStrictBd g l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, oEq (A := A) (σ := σ) g ▸ monoActLe g hφ⟩
/-- 用矩阵定义 points。 -/ def points : Set R.C.X := {x | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ x.pt.1 = R.U l}
/-- 证明与矩阵有关的存在性结论。 -/ private theorem midNumbers : R.C.DerMid {n | ∃ l : SubMatrixWordWordData A σ, l.WordCond ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (lId3 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (valEqS R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  rkEqSm := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvPPoly2 (-ϑ), (neg_neg ϑ ▸ R.hEq6 (-ϑ) l :).symm⟩
  ne := ⟨_, o, negZeroLBound, rfl⟩
/-- 证明 ClNonemp (closure (points R))。 -/ theorem closurePoints : ClNonemp (closure (points R)) := (midNumbers R).closureMembership_2
/-- 证明x的归属条件。 -/ theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (points R)) (h0 : R.C.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ points R | R.C.toLatSys.logIdx x'.pt.1 = 0} := (midNumbers R).xMemClosure hx h0
variable {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
/-- 改写后证明 totalRank 𝔏 = 1。 -/ theorem oneEq_196 : totalRank 𝔏 = 1 := by
  rw [totalRank, ← 𝔘.idealIncEqTop]
  exact tendsto_nhds_unique (𝔘.tendstoGtTop8 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
/-- 证明 A.M.Sub Unit, (∀ J, A.StepGen (S' J)) 等条件。 -/ theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word opTgt using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (RLat.aEqB5 (tendsto_nhds_unique (𝔘.tendstoGtStep2 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun J => (opTgt J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
/-- 由双向不等式得到与grpOver有关的存在性结论。 -/ theorem sub26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧ (∀ S, R.C.locRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.StepGen (S J)), grpOver (𝔘.cls S) = R.U (midFldGt S h) := by
  choose rep word cls using subEqS 𝔘
  refine ⟨⟨fun S => R.U (midFldGt (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendstoGt_14 R _ _).1, fun S => ?_, fun S h => le_antisymm ?_ ?_⟩
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendstoGt_14 R _ (word S)).2 (𝔘.tendstoGtTop8 (rep S))).trans (congrArg val (cls S))
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).le)
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).ge)
/-- 用GeoPlace.placeAux_4定义 placeAux_13。 -/ def placeAux_13 : GeoPlace 𝔏 := GeoPlace.placeAux_4 R.C (oneEq_196 𝔘) (sub26 R 𝔘).choose (sub26 R 𝔘).choose_spec.1
  (sub26 R 𝔘).choose_spec.2.1
/-- 逐步推得与l有关的存在性结论。 -/ private theorem placeEq_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeAux_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPPoly2 β (midFldGt S h), (congrArg (R.C.scale (-β)) ((sub26 R 𝔘).choose_spec.2.2 S h)).trans (R.hEq6 β _).symm⟩
/-- 逐步推得左端元素属于 closure (points R)。 -/ private theorem placeMemClosure_2 {y : L2F 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.LowS r) :
    (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have lub := (placeAux_13 R 𝔘).isLUB_realizeFilt y hy
  have low : R.U (mvPPoly2 (-r) o) ≤ ((placeAux_13 R 𝔘).realizeFiltration y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    have htop : ∀ v : GeoPlace 𝔏, v.realize ⊤ = v.T.o := fun v =>
      CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
    simp only [hr.low _ le_rfl, htop]
    exact (R.hEq6 (-r) o).trans (congrArg _ R.unitA)
  refine (midNumbers R).xIndep (φ := r) (lub.2 ?_) ⟨_, ⟨_, negZeroLBound.mvPPoly2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (placeAux_13 R 𝔘).pure (y.step β)
      exact ((CSys.monotoneA _ pure.1 CSys.lubMem).2 (pure.2.1.trans_eq (CSys.nId _))).trans
        (CSys.subNonnegLe (neg_le_neg h) CSys.lubMem)
    · simp only [hr.high _ h, GeoPlace.subEqBot, CSys.subEqBot4]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := placeEq_7 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := lId3 R (negZeroLBound.mvPPoly2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
/-- 证明左端元素属于 closure (points R)。 -/ theorem placeMemClosure (y : L2F 𝔏) : (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R) := by
  have dense : y ∈ closure {y : L2F 𝔏 | (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (points R)} := Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, opTgt⟩ := y.rangeStrictBd hε
      ⟨y', placeMemClosure_2 R 𝔘 fin hr, opTgt⟩
  exact (isClosed_closure.preimage (placeAux_13 R 𝔘).continuous_realizeFiltration).closure_subset dense
/-- 用placeAux_13定义 surjIffVal。 -/ def surjIffVal : GeoPlace 𝔏 :=
  { placeAux_13 R 𝔘 with
    B := closure (points R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
/-- 求出 (surjIffVal R 𝔘).realize (𝔘.cls S) 的等价表达式。 -/
theorem grpOverEq_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : (surjIffVal R 𝔘).realize (𝔘.cls S) = R.U (midFldGt S h) :=
  (sub26 R 𝔘).choose_spec.2.2 S h
/-- 逐点验证与下确界有关的存在性结论。 -/ private theorem clsEqTop (g : ℕ → renamingGroup MAI) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧ γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have logAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S := fun J => A.rank_act (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.injEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logAbs, logAbs, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.hClsEqTendstoGt, logAbs]
  · rw [← 𝔘.idealIncEqTop, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appE _ _)
/-- 利用外延性证明与γ₀有关的存在性结论。 -/
theorem clsEq_4 (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2F 𝔏 → L2F 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧ ∀ y n, (surjIffVal R 𝔘).isUnitIffEval (γ y) = a.shiftBdSubty g ((surjIffVal R 𝔘).isUnitIffEval y) ∧
        (surjIffVal R 𝔘).b (γ y) (a.shiftBdSubty g n) = (surjIffVal R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hvAux, ht, hi⟩ := clsEqTop 𝔘 g
  have iso : Isometry (L2F.mapRank γ₀ hvAux ht) := .of_dist_eq (L2F.dist30 γ₀ hvAux ht hi)
  have grpOver : ∀ S, (surjIffVal R 𝔘).realize (γ₀ S) = a.app g ((surjIffVal R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [cls, grpOverEq_16 R 𝔘 S h, grpOverEq_16 R 𝔘 _ fun J => actApp _ (h J), ha, actEq_7]
  refine ⟨γ₀, L2F.mapRank γ₀ hvAux ht, cls, fun _ _ => rfl, iso, (surjIffVal R 𝔘).contPlaceEq _ (a.iso3 g) _
    iso.continuous (L2F.lipschitzOneEq γ₀ hvAux ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [L2F.negShift, L2F.negShift, L2F.msSndEq]
    rfl
  · have lub := (surjIffVal R 𝔘).isLUB_realizeFilt (L2F.mapRank γ₀ hvAux ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [L2F.stepE2, grpOver] at lub
    refine L2Pt.ext (Subtype.ext (a.app16 g (fun β => R.C.scaleC _ _ ((surjIffVal R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration _).pt.2) ((surjIffVal R 𝔘).isLUB_realizeFilt y hy) ?_))
    simp only [a.scale g _ _ ((surjIffVal R 𝔘).pure _).1]
    exact lub
/-- 逐步推得 a.shiftBdSubty g x ∈ closure (points R)。 -/
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI)
    {x : R.C.X} (hx : x ∈ closure (points R)) : a.shiftBdSubty g x ∈ closure (points R) := map_mem_closure (a.iso3 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨valStrictBd g l, h.valStrictBd g, (congrArg (a.app g) e).trans (ha g l)⟩
end SubMatrixWordWordData
end APF
end
end

section -- P.M38995
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CSys
variable {T : CSys} {A B n : T.Sub Unit}
/-- 证明 T.rel A B ≠ ∞。 -/ theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.relBd2 A _ B)
/-- 证明 A = B。 -/ theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvAux : T.toLatSys.logIdx B ≤ T.toLatSys.logIdx A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictGtInt Unit lt).not_ge hvAux)
/-- 由双向不等式得到 A ≤ B。 -/ theorem aLeB3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg
/-- 逐步推得 (T.rel (T.scale (-ε) n) n).toReal = ε。 -/ theorem relEq_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sId hC).ge.trans (subNonnegLe (by linarith) hC)
  have := comapNeEqInt (hSTendstoMem (-ε) hn) hn
  rw [comapNe, T.rel_eq_zero_of_le le, intE6 _ hn] at this
  simpa using this
/-- 逐步推得 A ≤ n。 -/ theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε =>
    (T.relBd2 A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => relDistinct_21 (hSTendstoMem (-ε) hn) hn
  exact aLeB3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relEq_78 hn hε.le).le
/-- 逐步推得 T.BddDegA (T.scale t n) (φ + |t|)。 -/
theorem BddDegA.rkEqSm {φ : ℝ} (h : T.BddDegA n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.BddDegA (T.scale t n) (φ + |t|) := by
  have ho := fun s => T.scaleC s _ (lubMem (T := T))
  constructor
  · refine (subNonnegLe (show t + φ ≤ _ by linarith [le_abs_self t]) lubMem).trans ?_
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t (ho _) hn).2 h.1
  · refine le_trans ?_ (subNonnegLe (show _ ≤ t + -φ by linarith [neg_abs_le t]) lubMem)
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t hn (ho _)).2 h.2
end CSys
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {y : L2F 𝔏} {R φ δ : ℝ}
/-- 逐步推得 (v.realizeFiltration y).pt.1 ≤ n。 -/ theorem grpOverBound_3 (hy : y.LowS R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine CSys.aLeB3 (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  have le : (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.isLUB_realizeFilt _ (hy.rangeInlBound_2 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((CSys.monotoneA _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2F.stepBoundAux_7 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.relBd2 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitzWith5.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration _).pt.2) h₁).trans
    ((CSys.relLeDist2 _ _).trans (h₂.trans h₃))
/-- 给出 |v.b y n - v.b y' n| 的上界。 -/ theorem distSubSelf (y y' : L2F 𝔏) {n} (h0 : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o h0 v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y y') dist_nonneg)
/-- 给出 |v.b y n - v.b y n'| 的上界。 -/ theorem distH0 (y : L2F 𝔏) {n n'} (h0 : v.intE n = 0) (h0Aux : v.intE n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.natAbsEqMul 0 0 0 n
  have h := (v.intgIdL y 0).2.2.2.2 n n' h0 h0Aux
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y 0) dist_nonneg)
/-- 改写后证明 v.T.limTop2 (v.realize ⊥) n.pt.1 = 0。 -/ theorem grpOverEqZero_3 (n : v.T.toLatSys.X) : v.T.limTop2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 v.T.limTop2 (v.realize ⊤) n.pt.1 = 0。 -/ theorem grpOverEqZero_4 {n : v.T.toLatSys.X} (h0 : v.intE n = 0) : v.T.limTop2 (v.realize ⊤) n.pt.1 = 0 := by
  have := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at this
  have htop : v.realize ⊤ = v.T.o := CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
  rw [htop, this]
  exact mul_eq_zero_of_right _ h0
/-- 以 φ * (val S' - val S) 为上界。 -/ theorem grpOverClosed {n : v.T.toLatSys.X} (hb : v.T.BddDegA n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limTop2 (v.realize S') n.pt.1 - v.T.limTop2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rank_realize, ← v.rank_realize]
  exact CSys.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb
/-- 以 δ * (2 * dist n L2Pt.o + φ) 为上界。 -/ theorem iocGrpOver (hy : y.LowS R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatSys.X} (h0 : v.intE n = 0)
    (hb : v.T.BddDegA n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Pt.o + φ) := by
  have h₁ := v.distSubSelf y (y.discretize δ 0 hδ) h0
  have h₂ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.grpOver2 _ (hy.rangeInlBound_2 hδ) n h0, hy.inlBoundEqIoc hδ (fun S => v.T.limTop2 (v.realize S) n.pt.1)
    (v.grpOverEqZero_3 n) (v.grpOverEqZero_4 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤ φ := by
    have rangeEqSub := iocEqAdd (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at rangeEqSub
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.grpOverClosed hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (RLat.strictMonotoneLe (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, rangeEqSub]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CRL.leTopNonnegLe (y.step ((-K + 1 : ℤ) * δ)), CRL.padicNonneg (y.step ((K + 1 : ℤ) * δ)), v.totalRank_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := L2Pt.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end GeoPlace
end APF
end
end

section -- P.M34001
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace UltrafilterFilterAtTopExpNonnegData
variable {σ : UltrafilterFilterAtTopExpNonnegData} {m m' : ℕ → ℕ}
/-- 要求存在 c 使 (m J : ℝ) ^ 3 ≤ c * σ.u J。 -/
def FilterCond_3 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
/-- 证明 1 ≤ σ.u J。 -/
theorem oneBound_229 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1
/-- 逐步推得 σ.FilterCond_3 m'。 -/ theorem FilterCond_3.mono (h : σ.FilterCond_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCond_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJA => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJA
/-- 用线性估计证明 σ.FilterCond_3 fun J => m J + m' J。 -/
theorem FilterCond_3.add (h : σ.FilterCond_3 m) (h' : σ.FilterCond_3 m') : σ.FilterCond_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith
/-- 改写后证明 σ.FilterCond_3 fun J => k * m J。 -/ theorem FilterCond_3.algMapA6 (h : σ.FilterCond_3 m) (k : ℕ) : σ.FilterCond_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJA => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA (by positivity)
/-- 化简后得到 σ.FilterCond_3 fun _ => 1。 -/
theorem filterCondGtOne (σ : UltrafilterFilterAtTopExpNonnegData) : σ.FilterCond_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJA => by simpa using hJA⟩
/-- 利用单调性证明 (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) 的沿滤子的收敛性。 -/ theorem FilterCond_3.tendstoGt_6 (h : σ.FilterCond_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEnt (m J))) : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (SubMatrixWordWordData.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJA hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr
/-- 改写后证明极限的等式。 -/ theorem FilterCond_3.tendstoGtMul (h : σ.FilterCond_3 m) : Tendsto (fun J => lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valNonneg22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (Nat.one_le_cast.2 e)
end UltrafilterFilterAtTopExpNonnegData
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {l : SubMatrixWordWordData A σ} {S : ℕ → A.M.Sub Unit}
/-- 逐步推得mvPPoly2的等价条件。 -/ theorem belowIff_8 {hS : ∀ J, A.StepGen (S J)} {ϑ : ℝ} :
    mvPPoly2 ϑ (midFldGt S hS) ≤ l ↔ BelowA σ S (fun J => expAux_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expAux_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明极限的等式。 -/ theorem tendstoGtMatrix_13 (h : l.WordCond) (hS : ∀ J, A.StepGen (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratDefect (dirSp (l.S J) (S J)) (Matrix.fromCols (l.t J) (expAux_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.U l ⊔ R.C.scale (-φ) (R.U (midFldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPPoly2 φ (midFldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPPoly2 φ (midFldGt S hS)) = _ from R.hEq6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtCols, equivFinEquivEq]
  congr 1
  refine submodSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (smsSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl
end SubMatrixWordWordData
end APF
end
end

section -- P.M46329
open Set
open scoped NNReal
noncomputable section
namespace APF.GeoPlace.InfSupAssocOfLeSupMemTheory
open CSys CSys.ClCmp
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {z z' : L2F 𝔏}
/-- 证明 v.realize S ∈ v.T.C Unit。 -/ theorem mvPNeIsHom (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1
/-- 证明 v.realize S ≤ v.T.o。 -/ theorem subMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nId v.T.o ▸ (v.pure S).2.1
/-- 证明 (v.realizeFiltration z).pt.1 ∈ v.T.C Unit。 -/
theorem realizeFiltration_mem (z : L2F 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2
/-- 给出 v.realize (z.step c) 的上界。 -/
theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneA c (v.T.scaleC _ _ (mvPNeIsHom v _)) (realizeFiltration_mem v z)).2 ((v.isLUB_realizeFilt z hz).1 (mem_range_self c))
  rwa [← CSys.singleEqMul _ _ (mvPNeIsHom v _), add_neg_cancel, sId (mvPNeIsHom v _)] at le
/-- 构造满足上确界条件的 M。 -/ theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2F.stepA2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFilt z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneA _ (mvPNeIsHom v _) CSys.lubMem).2 (subMonoLe v _)).trans
      (subNonnegLe (neg_le_neg h₁) CSys.lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneA _ (mvPNeIsHom v _) (mvPNeIsHom v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPNeIsHom v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot4]
    exact bot_le
/-- 以 v.T.subA φ (v.realize (z.step (c - φ))) 为上界。 -/ theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subA φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPNeIsHom v _
  have ho : v.T.o ∈ v.T.C Unit := CSys.lubMem
  have exMatFull := (monotoneA c (realizeFiltration_mem v z) ((v.T.C Unit).sup_mem (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho), ← CSys.singleEqMul _ _ hS, ← CSys.singleEqMul _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exMatFull
  have pure := pureNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sId ho, sId hS] at pure
  refine (inf_le_inf_left _ exMatFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subA, nId]
/-- 逐步推得距离的比较关系。 -/ theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatSys.relNe (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBd _ ((inf_le_inf_right _ (subMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBd3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqReal c (realizeFiltration_mem v z) (realizeFiltration_mem v z')
end APF.GeoPlace.InfSupAssocOfLeSupMemTheory
end
end

section -- P.M02194
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
export APF.ResGeo (MSS prodMes Loc eventProb LocU Indep moveVar)
/-- 为类型推断提供 MulAction 实例。 -/ instance : MulAction ProjVarsAux smVarieties where
  smul g Z i := moveVar (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- 以 fun i => (u i : ℤ) 定义此量。 -/ abbrev coeffEqSupp (u : ℕ → ℕ) : unifOnA := fun i => (u i : ℤ)
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 以 limUnder (R.U : Filter ℕ) f 定义此量。 -/ noncomputable def mvPIffHyperfilter (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
/-- 引入条件 δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i。 -/ def FilterRealCond (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
/-- 记录与R.FilterRealCond有关的约束。 -/ def RealCond_2 (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | Z i ω ≠ Z' i ω}
/-- 记录与R.FilterRealCond有关的约束。 -/ def SameLaw {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (prodMes.map fun ω α => Z' α i ω)
/-- 给出 logLeRk2 的逐点定义。 -/ noncomputable def logLeRk2 (z : ℕ → ℝ) : ℝ := R.mvPIffHyperfilter fun i => z i / R.J i
/-- 用存在条件刻画与积有关的性质。 -/ def FilterLogCond (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
/-- 要求 (∀ α i, Loc (Z α i)) 等条件。 -/ def LocMeasureCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLogCond (z α)) ∧ R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i))
/-- 记录与R.LocMeasureCond_2有关的约束。 -/ def MesUnif (Z : smVarieties) (z : ℕ → ℝ) : Prop := R.LocMeasureCond_2 (fun _ : Unit => Z) fun _ => z
/-- 记录与R.FilterRealCond有关的约束。 -/ def MeasureUniformOnCond_3 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (Q : σ → ℕ → ℕ) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
/-- 要求存在 C 使 (|u i| : ℝ) ≤ Real.exp (C * R.J i)。 -/ def FilterExp2 (u : unifOnA) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
/-- 记录与R.FilterRealCond有关的约束。 -/ def BelowA (Y : smVarieties) (N : ℕ → ℝ) : Prop := R.FilterRealCond fun i => prodMes.real {ω | N i < |(Y i ω : ℝ)|}
/-- 用素数定义 subA。 -/ noncomputable def subA (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
/-- 用基数定义 ncardCard。 -/ noncomputable def ncardCard (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.subA i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.subA i).card
/-- 化简后得到关于极限的断言。 -/ theorem tendstoNcardCard_2 : Tendsto (R.ncardCard Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [ncardCard]
/-- 证明 (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) 的沿滤子的收敛性。 -/
theorem tendstoNcardCard_3 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.subA i).finite_toSet.subset fun P hP => hP.1)
/-- 利用外延性证明关于极限的断言。 -/ theorem tendstoNcardCard {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.ncardCard (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.subA i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.subA i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.subA i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold ncardCard
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
/-- 用极限定义 algMapGt。 -/ def algMapGt : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendstoNcardCard_2
  sets_of_superset := R.tendstoNcardCard_3
  inter_sets := R.tendstoNcardCard
/-- 给出 filterPrimes 的逐点定义。 -/ def filterPrimes : Filter (ℕ × Nat.Primes) := R.algMapGt.comap fun p => (p.1, p.2.1)
/-- 记录与乘方有关的约束。 -/ def MeasureUniformOnCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) : Prop :=
  (fun p : ℕ × ℕ => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.algMapGt]
    fun p => 1 / R.J p.1
/-- 记录与R.FilterRealCond有关的约束。 -/ def ProdRealCond {τ : Type} [Fintype τ] (Z : smVarieties) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω))
/-- 记录与R.FilterRealCond有关的约束。 -/
def RealZMODCond (Q : ℕ → ℕ) (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
/-- 要求满足 R.MeasureUniformOnCond_3 Z Q。 -/ def subfieldAux_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.FilterExp2 (coeffEqSupp (Q α))) →
    (∀ α, Q α = 1 ∨ R.logLeRk2 (fun i => Real.log (Q α i)) < t α) → R.MeasureUniformOnCond_3 Z Q
/-- 用存在条件刻画与模整数环有关的性质。 -/ def FilterPrimesPrimes {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties)
    (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) : Prop := (∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => eventProb fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterPrimes]
      fun p => 1 / R.J p.1
/-- 用存在条件刻画与积有关的性质。 -/ def ProjectiveVarietiesPairwiseCond {ι : Type} (H : ι → Set ProjVarsAux) : Prop :=
  ∃ (g : ProjVarsAux) (I : ι → ℕ → Finset MAI), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : sgEquiv).1 ω m = ω m}
end UFTopUnif
end APF.Ultralimits
end

section -- P.M66599
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.ArHeights6
section Pi
variable {α : Type} [MeasurableSpace α] {σ τ : Type} [Fintype σ] [Fintype τ] (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
/-- 证明Measure.pi的等式。 -/ theorem measureEq_23 (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν := (measurePreserving_eval (fun _ : Unit => ν) ()).map_eq
/-- 证明ν.map的等式。 -/ theorem measureEq_20 (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν := (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi
section Box
end Box
end APF.Ultralimits.ArHeights6
end

section -- P.M60024
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section IsCMConditionUniformBoundsCondition
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
end IsCMConditionUniformBoundsCondition
/-- 逐步推得和式的比较关系。 -/ theorem realBound_5 {σ : Type} [Fintype σ] (Z Z' : σ → MSS → ℤ) :
    prodMes.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, prodMes.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)
open Classical in
/-- 分情况证明prodMes.map的等式。 -/ private theorem measureEq_46 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : MSS → ∀ β, ArHeights6.box (w β)} (hE : LocU E) :
    prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := msA (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx : ∀ β, x β ∈ ArHeights6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
/-- 化简后得到 ℤ, (∀ β, Loc (W β)) 等条件。 -/ private theorem locEqMeasure {σ τ : Type} [Fintype σ] [Fintype τ] {Z : MSS → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → MSS → ℤ, (∀ β, Loc (W β)) ∧ (prodMes.map (fun ω β => W β ω) = Measure.pi fun β => mes4 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z prodMes := by
  classical
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, hE, hi⟩ := ResGeo.isRatLeSqrt (∀ β, ArHeights6.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), measureEq_46 hE, indepFunA ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e
namespace UFTopUnif
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 证明 R.J (R.U : Filter ℕ) atTop 的沿滤子的收敛性。 -/ theorem tendstoFilter : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJA.mono_left R.hU
/-- 证明关于极限的断言。 -/ theorem tendstoFilter_2 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.mvPIffHyperfilter f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
/-- 证明 R.mvPIffHyperfilter f = x。 -/ theorem limsupReal {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.mvPIffHyperfilter f = x := h.limUnder_eq
/-- 证明极限的比较关系。 -/ private theorem tendstoMemIcc {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) ∧ 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendstoFilter.eventually_gt_atTop 0] with i a b hJA
    exact ⟨div_nonneg a hJA.le, (div_le_iff₀ hJA).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
    tendstoFilter_2 (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩
/-- 逐步推得 z i 非负。 -/ theorem FilterLogCond.valNonneg3 {z} (h : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
/-- 证明极限的等式。 -/ theorem FilterLogCond.tendstoGtTop5 {z} (h : R.FilterLogCond z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
  (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).1
/-- 证明 0 ≤ R.logLeRk2 z 等条件。 -/ theorem FilterLogCond.valueNonneg_55 {z} (h : R.FilterLogCond z) : 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z < 2 :=
  ⟨(tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.1, (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
/-- 用线性估计证明 R.FilterLogCond z 等条件。 -/ theorem tEq_2 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLogCond z ∧ R.logLeRk2 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, limsupReal h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendstoFilter.eventually_gt_atTop 0]
    with i hi hJA
  exact ((div_lt_iff₀ hJA).1 hi).le
/-- 选取 C 使 0 ≤ C。 -/ private theorem FilterExp2.filterNonneg {u : unifOnA} (h : R.FilterExp2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJA
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJA))
/-- 改写后证明对数的比较关系。 -/ theorem FilterExp2.filterGtLog {u : ℕ → ℕ} (h : R.FilterExp2 (coeffEqSupp u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (u i) := by
  obtain ⟨C, hC0Aux, hC⟩ := h.filterNonneg
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJA
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hC0Aux hJA
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendstoMemIcc (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
/-- 利用单调性证明 R.FilterExp2 (u + v)。 -/ theorem FilterExp2.add {u v : unifOnA} (h : R.FilterExp2 u) (h' : R.FilterExp2 v) : R.FilterExp2 (u + v) := by
  obtain ⟨C, hC0Aux, hC⟩ := h.filterNonneg
  obtain ⟨D, hD0, hD⟩ := h'.filterNonneg
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendstoFilter.eventually_ge_atTop 1] with i hu hvAux hJA
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
/-- 利用单调性证明 R.FilterExp2 (u * v)。 -/ theorem FilterExp2.mul {u v : unifOnA} (h : R.FilterExp2 u) (h' : R.FilterExp2 v) : R.FilterExp2 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hvAux
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
/-- 化简后得到 R.FilterExp2 (-u)。 -/ theorem FilterExp2.exAlgClos {u : unifOnA} (h : R.FilterExp2 u) : R.FilterExp2 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
/-- 用线性估计证明 R.FilterExp2 fun _ => c。 -/ theorem cGt (c : ℤ) : R.FilterExp2 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendstoFilter.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]
/-- 证明 R.FilterRealCond fun _ => 0。 -/ theorem zeroGt : R.FilterRealCond fun _ => 0 := isBigO_zero _ _
/-- 证明 R.FilterRealCond fun i => δ i + δ' i。 -/
theorem FilterRealCond.add {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (h' : R.FilterRealCond δ') : R.FilterRealCond fun i => δ i + δ' i := IsBigO.add h h'
/-- 证明 R.FilterRealCond fun i => c * δ i。 -/
theorem FilterRealCond.algMapA6 {δ : ℕ → ℝ} (h : R.FilterRealCond δ) (c : ℝ) : R.FilterRealCond fun i => c * δ i := IsBigO.const_mul_left h c
/-- 证明 R.FilterRealCond fun i => ∑ α, δ α i。 -/
theorem FilterRealCond.mprA {δ : σ → ℕ → ℝ} (h : ∀ α, R.FilterRealCond (δ α)) : R.FilterRealCond fun i => ∑ α, δ α i := IsBigO.fun_sum fun α _ => h α
/-- 逐步推得 R.FilterRealCond δ。 -/ theorem FilterRealCond.mono' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.FilterRealCond δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
/-- 证明 R.FilterRealCond δ。 -/
theorem FilterRealCond.mono {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.FilterRealCond δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
/-- 证明 R.FilterRealCond δ'。 -/
theorem FilterRealCond.congr' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.FilterRealCond δ' :=
  IsBigO.congr' h e EventuallyEq.rfl
/-- 化简后得到 R.RealCond_2 Z Z。 -/ theorem RealCond_2.reflA (Z : smVarieties) : R.RealCond_2 Z Z := by simpa [RealCond_2] using zeroGt
/-- 化简后得到 R.RealCond_2 Z' Z。 -/ theorem RealCond_2.symm {Z Z'} (h : R.RealCond_2 Z Z') : R.RealCond_2 Z' Z := by simpa only [RealCond_2, ne_comm] using h
/-- 证明R.RealCond_2的等式。 -/ theorem RealCond_2.comp {Z Z' : σ → smVarieties} (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.RealCond_2 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω := (FilterRealCond.mprA h).mono (fun _ => measureReal_nonneg) fun i =>
    (realBound_5 (Z · i) (Z' · i)).trans' (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc))
/-- 证明 R.SameLaw Z' Z。 -/ theorem SameLaw.symm {Z Z' : σ → smVarieties} (h : R.SameLaw Z Z') : R.SameLaw Z' Z :=
  FilterRealCond.congr' h (Eventually.of_forall fun _ => absMesEq _ _)
/-- 逐步推得 R.SameLaw Z Z'。 -/ theorem monoValueNonneg_3 {Z Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) : R.SameLaw Z Z' := (FilterRealCond.mprA h).mono (fun _ => valNonneg27 _ _) fun i =>
    (realBd3 (ResGeo.Loc.prodSubms (l · i)) (ResGeo.Loc.prodSubms (l' · i))).trans (realBound_5 (Z · i) (Z' · i))
/-- 改写后证明 R.SameLaw (fun α => g • Z α) Z。 -/
theorem zeroGtCongrGt {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) : R.SameLaw (fun α => g • Z α) Z := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := prodMes) (msGt2 (l · i)) (msSm (g i)⁻¹)
  rw [mesEqInfPiEq] at h
  rw [h]
  exact (valEqZero39 _).symm
/-- 证明 R.LocMeasureCond_2 Z' z。 -/ theorem LocMeasureCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.LocMeasureCond_2 Z' z := ⟨l', h.2.1, (FilterRealCond.add hl.symm h.2.2).mono (fun _ => valNonneg27 _ _) fun _ => addBd17 _ _ _⟩
/-- 证明 R.SameLaw Z Z'。 -/
theorem LocMeasureCond_2.monoNonneg {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 Z' z) : R.SameLaw Z Z' :=
  (FilterRealCond.add h.2.2 h'.2.2).mono (fun _ => valNonneg27 _ _) fun _ =>
    (addBd17 _ _ _).trans_eq (congrArg _ (absMesEq _ _))
/-- 证明 R.LocMeasureCond_2 (fun α => g • Z α) z。 -/
theorem LocMeasureCond_2.smul {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (g : ProjVarsAux) : R.LocMeasureCond_2 (fun α => g • Z α) z :=
  h.monoValueNonneg_2 (fun α i => (h.1 α i).locA (g i)) (zeroGtCongrGt h.1 g).symm
/-- 改写后证明R.FilterRealCond的等式。 -/ theorem LocMeasureCond_2.measureGt_2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => mes4 (z α i)).map (F i)) := by
  refine FilterRealCond.mono h.2.2 (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (msGt2 (h.1 · i))] at this
/-- 化简后得到 R.LocMeasureCond_2 (Z ∘ e) (z ∘ e)。 -/
theorem LocMeasureCond_2.comp {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (e : τ ↪ σ) : R.LocMeasureCond_2 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ArHeights6.mes11, Function.comp_apply] using h.measureGt_2 fun _ x β => x (e β)⟩
/-- 证明 R.MesUnif (Z α) (z α)。 -/ theorem LocMeasureCond_2.addGtLog {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) : R.MesUnif (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩
/-- 化简后得到R.FilterRealCond的等式。 -/
theorem MesUnif.measureGt {Z z} (h : R.MesUnif Z z) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
  simpa only [ArHeights6.measureEq_23] using LocMeasureCond_2.measureGt_2 h fun _ x => x ()
/-- 改写后证明 R.MesUnif Z z。 -/ theorem monoValueNonneg_4 {Z : smVarieties} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLogCond z)
    (h : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i))) : R.MesUnif Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => valNonneg27 _ _) fun i => ?_⟩
  have := ciSupLeApplyLe (prodMes.map (Z i)) (mes4 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (msA (l i)), ArHeights6.measureEq_20] at this
/-- 逐步推得 R.BelowA Z fun i => Real.exp (z i)。 -/ theorem MesUnif.finEqRk {Z z} (h : R.MesUnif Z z) : R.BelowA Z fun i => Real.exp (z i) := by
  refine h.measureGt.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := realBd (prodMes.map (Z i)) (mes4 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (msA (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (mes4 _), ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 逐步推得 R.ProdRealCond (Z α) (Z ∘ e)。 -/
theorem LocMeasureCond_2.measureGtMono {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ProdRealCond (Z α) (Z ∘ e) := by
  have h₀ := h.measureGt_2 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measureGt_2 fun _ x => x α
  have h₂ := h.measureGt_2 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => valNonneg27 _ _) fun i => (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  rw [ArHeights6.mes18 _ α e he, absMesEq]
  exact prodLeAdd _ _ _ _
/-- 改写后证明R.ProdRealCond的等式。 -/
theorem ProdRealCond.comp {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.ProdRealCond Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ProdRealCond Z fun β i ω => f β i fun α => V α i ω := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
/-- 改写后证明 R.ProdRealCond Z V。 -/ theorem zeroGtCongr {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) prodMes) : R.ProdRealCond Z V := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (msA (l i)).aemeasurable
    (msGt2 (l' · i)).aemeasurable).1 (h i), valEqZero39]
/-- 逐点验证R.LocMeasureCond_2的等式。 -/
theorem LocMeasureCond_2.option {V : σ → smVarieties} {v} (h : R.LocMeasureCond_2 V v) {Z z} (hZImpl : R.MesUnif Z z) (hi : R.ProdRealCond Z V) :
    R.LocMeasureCond_2 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (FilterRealCond.add hi (hZImpl.measureGt.add h.2.2)).mono (fun _ => valNonneg27 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [hZImpl.1 (), h.1 α]
  · rintro (_ | α)
    exacts [hZImpl.2.1 (), h.2.1 α]
  have h₁ := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω))
    ((mes4 (z i)).prod (Measure.pi fun α => mes4 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msGt2 (h.1 · i))), ArHeights6.prodEqMes] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((addBd17 _ _ _).trans (add_le_add le_rfl (prodLeAdd _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl
/-- 选取 g 使 R.RealCond_2 (g • Z α) (Z' α)。 -/ theorem existsProjectiveVarietiesReal {Z Z' : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : ∃ g : ProjVarsAux, ∀ α, R.RealCond_2 (g • Z α) (Z' α) := by
  choose g hg using fun i => realBd2 (ResGeo.Loc.prodSubms (h · i)) (ResGeo.Loc.prodSubms (h' · i))
  refine ⟨g, fun α => FilterRealCond.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)
/-- 化简后得到 smVarieties, R.LocMeasureCond_2 W w 等条件。 -/
private theorem measureEq_45 {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCond (w β)) :
    ∃ W : τ → smVarieties, R.LocMeasureCond_2 W w ∧ (∀ i, prodMes.map (fun ω β => W β i ω) = Measure.pi fun β => mes4 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) prodMes := by
  choose W hl hPowEqMatrix hi using fun i => locEqMeasure (ResGeo.Loc.prodSubms (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hPowEqMatrix, hi⟩
  simpa only [hPowEqMatrix, valEqZero39] using zeroGt
/-- 选取 W 使 R.MesUnif W w。 -/ theorem indepFunGt {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLogCond w) :
    ∃ W : smVarieties, R.MesUnif W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) prodMes := by
  obtain ⟨W, hW, -, hi⟩ := measureEq_45 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.addGtLog (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
/-- 逐点验证 smVarieties, R.LocMeasureCond_2 W w 等条件。 -/
theorem elimGt_3 {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCond (w β)) :
    ∃ W : τ → smVarieties, R.LocMeasureCond_2 W w ∧ (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) prodMes) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ), R.LocMeasureCond_2 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.LocMeasureCond_2 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hPowEqMatrix, hi⟩ := measureEq_45 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => valNonneg27 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have divisorsImageInr := msGt2 (hY.1 · i)
  have max18 := msGt2 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) prodMes :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := ciSupLeApplyLe (prodMes.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => mes4 (y γ i)).prod (Measure.pi fun β => mes4 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (divisorsImageInr.prodMk max18), ArHeights6.mesId15,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map divisorsImageInr.aemeasurable max18.aemeasurable).1 hind, hPowEqMatrix] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((prodLeAdd _ _ _ _).trans_eq (by rw [valEqZero39, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl
/-- 用carrier定义 subgroupSubgroupEquiv。 -/ private def subgroupSubgroupEquiv (I : Finset MAI) : Subgroup sgEquiv where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)
/-- 选取 K 使 (K : Set ProjVarsAux) = H a。 -/
theorem ProjectiveVarietiesPairwiseCond.projectiveVarietiesEq {ι : Type} {H : ι → Set ProjVarsAux} (h : ProjectiveVarietiesPairwiseCond H) (a : ι) :
    ∃ K : Subgroup ProjVarsAux, (K : Set ProjVarsAux) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => subgroupSubgroupEquiv (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rfl
end UFTopUnif
end APF.Ultralimits
end

section -- P.M28661
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用归纳法证明 succBoxMem u N = RMA.succBoxMem u N。 -/ private theorem succAddEq3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
/-- 改写后证明 spanList u (n + 1) = distUnder u n。 -/ private theorem add487 (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, succAddEq3, add52, Nat.cast_succ]
/-- 改写后证明 dist (spanList u N) (spanList u' N) ≤ δ。 -/ theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanList u N) (spanList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanList, succBoxMem] using h0
  | succ n =>
    rw [add487, add487]
    exact distLeR3 n fun i hi => h i (Nat.lt_succ_of_le hi)
end Cone
section G
variable {X : Type} [MulAction MixRen X] {Γ Δ Θ : Type}
variable [MetricSpace X] [RMA X] [CAT0 X]
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 证明 RenamingDisjoint I (stabProj Z u)。 -/ theorem projEqRenamingZEq {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end

section -- P.M68071
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 改写后证明 dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z'。 -/ theorem distEqSub_2 {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : DetBy Z' Z) :
    dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z' := by
  rw [intIoi, radiusentropy h, radiusentropy (h.rootConjecture h'), coneDetermined h h']
  ring
end APF.ResGeo
end
end
