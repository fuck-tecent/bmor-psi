import Conjectures.Goldbach.AlreadFieldsDiscriminant.WordMatrices
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeWeightedDegrees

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

/- P.M34001 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordScale
variable {σ : WordScale} {m m' : ℕ → ℕ}
/-- 要求所需的c存在。 -/
def FilterCond_3 (σ : WordScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
/-- 验证σ.u至少为一。 -/
theorem oneBound_229 (σ : WordScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1
/-- 由h.imp推出σ.FilterCond_3。 -/
theorem FilterCond_3.mono (h : σ.FilterCond_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCond_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJA => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJA
/-- 由线性关系推出σ.FilterCond_3。 -/
theorem FilterCond_3.add (h : σ.FilterCond_3 m) (h' : σ.FilterCond_3 m') : σ.FilterCond_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith
/-- 改写后证明σ.FilterCond_3。 -/
theorem FilterCond_3.algMapA6 (h : σ.FilterCond_3 m) (k : ℕ) : σ.FilterCond_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJA => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA (by positivity)
/-- 化简后证明σ.FilterCond_3。 -/
theorem filterCondGtOne (σ : WordScale) : σ.FilterCond_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJA => by simpa using hJA⟩
/-- 由线性关系推出Tendsto。 -/
theorem FilterCond_3.tendstoGt_6 (h : σ.FilterCond_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEnt (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (MatrixWindow.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJA hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr
/-- 改写后证明Tendsto。 -/
theorem FilterCond_3.tendstoGtMul (h : σ.FilterCond_3 m) : Tendsto (fun J => lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valNonneg22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (Nat.one_le_cast.2 e)
end WordScale
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {l : MatrixWindow A σ} {S : ℕ → A.M.Sub Unit}
/-- 由trans推出mvPPoly2的上界。 -/
theorem belowIff_8 {hS : ∀ J, A.StepGen (S J)} {ϑ : ℝ} :
    mvPPoly2 ϑ (midFldGt S hS) ≤ l ↔ BelowA σ S (fun J => expAux_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expAux_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明Tendsto。 -/
theorem tendstoGtMatrix_13 (h : l.WordCond) (hS : ∀ J, A.StepGen (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratDefect (dirSp (l.S J) (S J)) (Matrix.fromCols (l.t J) (expAux_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.U l ⊔ R.C.scale (-φ) (R.U (midFldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPPoly2 φ (midFldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPPoly2 φ (midFldGt S hS)) = _ from R.hEq6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtCols, equivFinEquivEq]
  congr 1
  refine submSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (smsSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl
end MatrixWindow
end APF
end
end

/- P.M60125 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale}
/-- 改写后证明幂恒等式。 -/
theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]
/-- 按条件分段定义matrixAux_626。 -/
def matrixAux_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0
/-- 借助单调性证明StepLog2。 -/
theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLog2 (matrixAux_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixAux_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le
/-- 逐点验证NullH。 -/
theorem nullCondMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinFm.IntStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullH (matrixAux_626 x r a N) S (N • 1) (sub37 z r) (mat110 x r) := fun w hw => by
  have col : ∀ i, arAct A.M.W (matrixAux_626 x r a N) w i = matrixAux_626 x r a N i () • w () := fun i => by simp [arEqSum]
  constructor
  · refine AnalyticKronecker.iffEquiv.2 fun i => ?_
    rw [col, matrixAux_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actE, arEqEval, arEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixAux_626,
        Matrix.of_apply, ite_eq_left hj, mat110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixAux_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, smul_zero]
    · rw [AnalyticKronecker.subIff3.1 ((hz.exComputableCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]
variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}
/-- 由hl.algMapA6推出σ.FilterCond_3。 -/
theorem filterCondGtAdd (hl : σ.FilterCond_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCond_3 fun J => 2 * r J + 1 :=
  (((hl.algMapA6 c).mono hr).algMapA6 2).add σ.filterCondGtOne
/-- 由整数约束推出所需的C存在。 -/
theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (mat110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopA] with J hJA hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [mat110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJA
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA c.cast_nonneg
/-- 汇集fin、int等数据。 -/
structure LamFilterCondFinOneLeData (σ : WordScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  crossProductAux : σ.FilterCond_3 lam
  fin : ∀ J, A.IsFinGenerated (z J)
  int : ∀ J, BinFm.IntStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)
namespace LamFilterCondFinOneLeData
variable (h : LamFilterCondFinOneLeData σ lam c z r x ξ)
/-- 逐点定义sub69。 -/
def sub69 : MatrixWindow A σ :=
  ⟨fun J => 2 * r J + 1, fun J => sub37 (z J) (r J), fun J => mat110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterCondGtAdd h.crossProductAux h.range, existsFilterExp_2 h.range h.one_le h.lim⟩
/-- 沿滤子验证乘积的上界。 -/
theorem mulBoundAux_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.StepGen (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPPoly2 (ξ * b) (midFldGt S hS) ≤ h.sub69 := by
  refine belowIff_8.2 ⟨fun J => matrixAux_626 (x J) (r J) (b * lam J) (expAux_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullCondMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopA] with J hJA hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJA
/-- 改写后证明乘积的上界。 -/
theorem mulBoundAux_185 : mvPPoly2 (ξ * -c) o ≤ h.sub69 :=
  h.mulBoundAux_81 (-c) _ fun J => ((h.int J).exComputableCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge
/-- 化简后证明h.sub69.WordCond。 -/
theorem mulNegMulBound : h.sub69.WordCond := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundAux_185⟩
/-- 借助单调性证明R.C.toLatSys.logIdx的上界。 -/
theorem intLeEvalNe {d : ArakDeg A} (R : (liEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ := by
  obtain ⟨C, hC, sections2⟩ := d.oneLeLog4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.crossProductAux.algMapA6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEnt (r J)) by rw [lamBinEnt]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valNonneg22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopA] with J hu
  rw [← add_div]
  gcongr
  exact sections2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterCondFinOneLeData
end MatrixWindow
end APF
end
end

/- P.M31322 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
/-- 由A.mass.le推出totalRank至多为一。 -/
theorem rangeLeAdd (A : AGG) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
/-- 逐点定义idlInc。 -/
def idlInc (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2F 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J
/-- 汇集le等数据。 -/
structure SignVec (σ : WordScale) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J
variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 验证lam非零。 -/
theorem SignVec.lamNeZero (hl : SignVec σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0
/-- 改写后证明cPair恒等式。 -/
private theorem matrixEq_209 (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z) = ultralimit σ.𝒰 (fun J => cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (APF.RMA.box ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J))) =
        (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) ∧
      ∀ a, (idlInc 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2F.LowS.lamE2 (hy.exComputableCase J), L2F.LowS.lamE2 (hz.exComputableCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩
/-- 改写后证明idlInc恒等式。 -/
theorem idealEqIio (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (idlInc 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixEq_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsE (hl.lamNeZero.mono fun J hJA => L2F.stepEq_33 hJA _ _)
/-- 由idealEqIio推出idlInc的上界。 -/
theorem idealInclusionLeCls (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) {b β : ℝ} (h : b < β) :
    (idlInc 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (idealEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
/-- 改写后证明乘积的上界。 -/
theorem clsLeIdealInclusion (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idlInc 𝔘 lam y).step β := by
  rw [idealEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
/-- 沿滤子验证idlInc。 -/
theorem idealInclusionLam (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) : (idlInc 𝔘 lam y).LowS c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (𝔘.clsE ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsE ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).high b h₁, Pi.bot_apply]
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtMatrix_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have bound : ∀ J, |cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matLeMul _ _).trans (mul_le_mul ((hy.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valNN _) c.cast_nonneg)
  rw [(matrixEq_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [mat9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 逐点验证idlInc恒等式。 -/
private theorem idealInclusionEqConst (hl : SignVec σ lam) : (idlInc 𝔘 lam fun J => (L2F.const (lam J) : A.M.F)) = L2F.const 1 := by
  have hy := SmSmH2.const A lam
  refine L2F.ext (funext fun β => ?_)
  rcases le_or_gt β 1 with h | h
  · rw [L2F.constEqTop2 h]
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2F.constEqTop2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2F.constEqBot3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_10 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) :
    Tendsto (fun J => (y J).mom1 / lam J) σ.𝒰 (𝓝 (idlInc 𝔘 lam y).mom1) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SmSmH2.const A lam).lam2 (Nat.le_add_left 1 c)) (hy.lam2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2F.matEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.matEqMul]
  field_simp
/-- 改写后证明idlInc恒等式。 -/
theorem idealInclusionEq_7 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    idlInc 𝔘 lam (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) := by
  have _ := hl
  rw [← (matrixEq_209 𝔘 hy hz).2.1, idlInc]
  simp only [boxE]
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtDist_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CRL L] (a b : L2F L), dist (ξ • a) b ^ 2 = ξ ^ 2 * cPair a a + cPair b b - 2 * ξ * cPair a b :=
    fun a b => by rw [intIoi, val3, mat4, matEqPow, matEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
/-- 逐点验证idlInc恒等式。 -/
theorem idealInclusionEq_18 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)).step β = γ₀ ((idlInc 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBd⟩ := 𝔘.injEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FMS.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealEqIio 𝔘 hl hy, idealEqIio 𝔘 hl (hy.valStrictBd g), iInf_subtype', iInf_subtype',
    CRL.directedSupEq γ.mono evalBd anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm
/-- 由hy推出A.SmSmH2。 -/
theorem lamAux_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SmSmH2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lam2 (hy J).2.2⟩
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLog_13 (hl : SignVec σ lam) (hz : A.SmSmH2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idlInc 𝔘 lam z).mom1) := by
  rw [L2F.mul2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJA => ?_)
  field_simp
/-- 由线性关系推出所需的l存在。 -/
theorem exWittTruncate (hl : SignVec σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFinGenerated (z J) ∧ BinFm.IntStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : MatrixWindow A σ, l.WordCond ∧ R.U l = ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.StepGen U →
        d.suppGtLog (l.S J) (l.t J) U = d.suppGtLog (sub37 (z J) (r J)) (mat110 (x J) (r J)) U := by
  have T : LamFilterCondFinOneLeData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.sub69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subAux_140 := fun S => ((surjIffVal R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale (-(ξ * b')) ((surjIffVal R 𝔘).realize ((idlInc 𝔘 lam z).step b)) ≤ R.U T.sub69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((CSys.monotoneA _ (subAux_140 _) (subAux_140 _)).2 ((surjIffVal R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverEq_16 R 𝔘 _ word]
    exact (R.hEq6 _ _).ge.trans (R.mono (T.mulBoundAux_81 b' word fun _ => le_rfl))
  have le : ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ≤ R.U T.sub69 := by
    refine (surjIffVal R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.valEqZero3, L2F.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (CSys.subNonnegLe (by simpa using hβ) (subAux_140 _)).trans this
      · rw [GeoPlace.subEqBot, CSys.subEqBot4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine CSys.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2F.stepBd hξ, show -β = -ε + -(β - ε) by ring, CSys.singleEqMul _ _ (subAux_140 _)]
      exact (CSys.monotoneA _ (R.C.scaleC _ _ (subAux_140 _)) (R.mem _)).2 this
  refine (CSys.aEqB_25 ((surjIffVal R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.intLeEvalNe R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjIffVal R 𝔘).intE8 _).ge
/-- 借助单调性证明Tendsto。 -/
theorem tendstoGt_30 {l : MatrixWindow A σ} (h : l.WordCond) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.StepGen (U J)) :
    Tendsto (fun J => d.suppGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limTop2 (R.U (midFldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, intE⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (CSys.comapNeEqInt2 pure mem φ).2
  rw [← CSys.comapNeE pure mem (CSys.BddDegA.mono hφ₀ h₁).2, CSys.nId, mul_comm] at value
  have lim := (intE.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((WordScale.FilterCond_3.algMapA6 l.rank 2).add σ.filterCondGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopA] with J hJA top hu
  have norm : StepLog2 (l.t J) (expAux_19 (σ.u J) φ) := fun k i => (hJA k i).trans <| by
    rw [expAux_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordEq := d.matLeCard2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordEq
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr
section Sum
variable {v : GeoPlace 𝔏} {n : v.T.toLatSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limTop2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim
/-- 用反证法证明差的上界。 -/
theorem stepBoundAux_54 (hy : ∀ J, A.IsFinGenerated (y J)) (hb : v.T.BddDegA n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, suppLeLog⟩ := h 0 0 le_rfl
    exact suppLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtTop8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtTop8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJA => matrixInr J hJA.le
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam8 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BddDegA n.pt.1 φ)
    (h0 : v.intE n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idlInc 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Pt.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeEq_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeEq_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeEq_26.ne'] at small
  have opTgt := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsA := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsA (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundAux_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBd
  have h₂ := (hy.exComputableCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBd (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2F.stepEq_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ opTgt
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, opTgt.1, opTgt.2]
end Sum
/-- 由整数约束推出Tendsto。 -/
theorem tendstoGtIoc_3 (hl : SignVec σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJA
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CRL.leTopNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FMS.valNonneg5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtIoc_2 (hl : SignVec σ lam) {l : MatrixWindow A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, intE⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.suppGtLog (l.S J) (l.t J) U - FMS.rank U * d.ratDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.botEqZero_2 (l.word J), FMS.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topEq_25, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limTop2 ((surjIffVal R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverEq_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatSys.logIdx _), CSys.add30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul intE)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BddDegA n.pt.1 (|φ| + |R.C.toLatSys.logIdx (R.U l)|) :=
    hn ▸ (CSys.BddDegA.mono hφ (le_abs_self φ)).scale (R.mem l) _
  have h0 : (surjIffVal R 𝔘).intE n = 0 := by
    change R.C.toLatSys.logIdx n.pt.1 = 0
    rw [hn, CSys.intE6 _ mem]
    simp
  have main := tendstoGtLam8 𝔘 (v := surjIffVal R 𝔘) lim hl (lamAux_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using intE.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.stepEq_33 hJA]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)
/-- 由tendstoGtIoc_2推出Tendsto。 -/
theorem tendstoGtIoc (hl : SignVec σ lam) {l : MatrixWindow A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * (R.C.toLatSys.logIdx (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopA.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm
end MatrixWindow
end APF
end
end

/- P.M33273 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLam_13 (hl : SignVec σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (r' J) ∧ BinFm.IntStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBd16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) ((surjIffVal R 𝔘).isUnitIffEval (ξ • idlInc 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := exWittTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have intE : R.C.toLatSys.logIdx (R.U l) = (ξ • idlInc 𝔘 lam z).mom1 := hU ▸ (surjIffVal R 𝔘).intE8 _
  have hz : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [intE, hU]; exact (surjIffVal R 𝔘).negNegStepEq _) (intE ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakDeg.logBd16]
/-- 由线性关系推出属于Finset.Ioc。 -/
theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.StepGen S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y r) (hz : BinFm.IntStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEnt r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.suppGtLog S₀ t (((APF.RMA.box (y) (z))).step i) := by
  have merge := d.toRHEqRank one_pos (Nat.one_le_cast.2 hr) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
    (fun U => d.suppGtLog S₀ t U + d.deg U) (by rw [d.botEqZero_2 h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundAux_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinFm.IntStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakDeg.D, hw.stepEqIoc _ d.degEqZero d.degEqZero2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakDeg.primesLog, D hy, D hz, D (hy.castBox hz), lamBinEnt, Nat.cast_add, ← two_mul]
  linarith
/-- 清分母后证明和式的上界。 -/
theorem idealInclusionBound_7 (hl : SignVec σ lam) (hc : 1 ≤ c) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ pointsCore R) (h0 : R.C.toLatSys.logIdx n.pt.1 = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b ((APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SmSmH2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.suppGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, CSys.sId (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (WordScale.FilterCond_3.add l.rank (WordScale.FilterCond_3.algMapA6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJA
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEnt, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionEq_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopA] with J hκ hJA top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * lamBinEnt (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEnt, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith
/-- 改写后证明和式的上界。 -/
theorem idealInclusionBound (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjIffVal R 𝔘).B) (h0 : (surjIffVal R 𝔘).intE n = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b ((APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjIffVal R 𝔘).b w (a i)) atTop (𝓝 ((surjIffVal R 𝔘).b w n)) := fun w => by
    have opTgt := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at opTgt
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjIffVal R 𝔘).distH0 w (ha i).2 h0) opTgt)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lam2 (Nat.le_add_right c 1)) (hz.lam2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2
end MatrixWindow
end APF
end
end

/- P.M03955 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由多项式不等式推出Tendsto。 -/
theorem tendstoGtLam20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJA h1
  have h1Core : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]
/-- 逐点验证Nonempty。 -/
theorem lamAux_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.LimitDegree 𝒰 u lam) := by
  let σ : WordScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam20 hlam hu⟩
  have hl : MatrixWindow.SignVec σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJA => by
    have := mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (MatrixWindow.liEqInl d σ).localNeZero2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CRL.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (MatrixWindow.rangeLeAdd A)
  obtain ⟨a, ha⟩ := MatrixWindow.subEqApp R
  obtain ⟨mv, algMap147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y → ∀ n,
      (MatrixWindow.surjIffVal R 𝔘).isUnitIffEval (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) =
        a.shiftBdSubty g ((MatrixWindow.surjIffVal R 𝔘).isUnitIffEval (MatrixWindow.idlInc 𝔘 lam y)) ∧
      (MatrixWindow.surjIffVal R 𝔘).b (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) (a.shiftBdSubty g n) =
        (MatrixWindow.surjIffVal R 𝔘).b (MatrixWindow.idlInc 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := MatrixWindow.clsEq_4 R 𝔘 a ha g
    have : (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) = γ (MatrixWindow.idlInc 𝔘 lam y) :=
      L2F.ext (funext fun β => by rw [h₁, MatrixWindow.idealInclusionEq_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := MatrixWindow.surjIffVal R 𝔘, cls := MatrixWindow.idlInc 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algMap147 g n).symm ▸ MatrixWindow.closureMembership R a ha g hn
            hIntegralEqEq := fun g n => (algMap147 g n).symm ▸ a.intE g n.pt.2
            oEq := fun g => (algMap147 g _).trans (a.baseActEq g)
            tendstoGtMatrix_4 := fun c y z => MatrixWindow.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => MatrixWindow.tendstoGtLam_10 𝔘 hl
            idealInclusionEq_7 := fun c y z => MatrixWindow.idealInclusionEq_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => MatrixWindow.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Pt.o).1.trans (algMap147 g _).symm
            sumCongrEq := fun c y g n hy => (algMap147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalAux_18 := fun c y z r' r x ξ h hx => ?_
            lamAux_30 := fun c y z κ hy hz h => MatrixWindow.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine MatrixWindow.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]
end ArakDeg
end APF
end
end

/- P.M90345 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open Filter
namespace APF.ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证所需的C存在。 -/
theorem existsAtTopFilterUpwards : ∃ C, d.NumMap C := by
  have h : ∀ᶠ C in atTop, d.NumMap C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopAux_17, d.mes4, d.atTopAux_11, d.atTopAux_9, d.atTopAux_14, d.atTopAux_10, d.atTopAux_15,
      d.atTopAux_19, d.atTopAux_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists
end APF.ArakDeg
end

/- P.M68977 -/
/- 用维特向量标架和格拉姆矩阵描述模的作用。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 记录valSr的组成与约束。 -/
inductive valSr
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
/-- 定义u的取值规则。 -/
def valSr.u : valSr → ℕ → ℕ | .fin u => u | .inf u => u
/-- 定义finInf的取值规则。 -/
def valSr.finInf : valSr → unifOnA | .fin u => coeffEqSupp u | .inf _ => 1
/-- 定义natDeg的取值规则。 -/
def valSr.natDeg : valSr → smVarieties → smVarieties → smVarieties
  | .fin u, X, Y => X + coeffEqSupp u • Y
  | .inf u, X, Y => coeffEqSupp u • X + Y
/-- 取对数定义depth。 -/
noncomputable def valSr.depth (R : UFTopUnif) (𝔭 : valSr) : ℝ := R.logLeRk2 fun i => Real.log (𝔭.u i)
/-- 要求in等条件同时成立。 -/
def valSr.SrLam (R : UFTopUnif) (𝔭 : valSr) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExp2 (coeffEqSupp 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
/-- 定义该量的取值规则。 -/
def valSr.LinearIndependentCond_2 (R : UFTopUnif) : valSr → valSr → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True
/-- 按条件分段定义wt。 -/
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
/-- 按条件分段定义top。 -/
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
/-- 汇集X、isoWithEq等数据。 -/
structure LocalGeometry (R : UFTopUnif) where
  X : Type
  [cone : MetricCone X]
  [act : MulAction ProjVarsAux X]
  isoWithEq : ∀ (g : ProjVarsAux) (x y : X), g • ((APF.Ultralimits.MetricCone.box (x) (y))) = (APF.Ultralimits.MetricCone.box (g • x) (g • y))
  projectiveVarieties_8 : ∀ (g : ProjVarsAux) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  mat11 : ∀ (g : ProjVarsAux) (x y : X), cPair (g • x) (g • y) = cPair x y
  D : X → ℝ
  valNonneg4 : ∀ x, 0 ≤ D x
  natAbsEqMul2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  antisymmInvSmulSmulEq : ∀ (g : ProjVarsAux) x, D (g • x) = D x
  lowerSemicontinuousAux : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  hClipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  repLeastLe : ∀ A x, D (clip A x) ≤ D x
  shortLipschitzWithLe : ∀ A x, radius (clip A x) ≤ radius x
  tendstoGtAtTop_11 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  hValuePos_7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → smVarieties) → (σ × Fin R.n → ℝ≥0) → X
  combEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties), (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z →
    ∃ c : CombAddEqMatrixCombData X (σ × Fin R.n) (cardEqT σ R.n κ), c.comb = K Z
  locLamGt : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) (g : ProjVarsAux) a, (∀ α, ∃ z, R.MesUnif (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCond_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) a, α ≠ γ →
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → R.FilterExp2 β → R.FilterExp2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MesUnif (β • Z α + χ • Z γ) z) → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundAux_50 : ∀ (Z : smVarieties) z (a : Fin R.n → ℝ≥0), R.MesUnif Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logLeRk2 z
  B : valSr → Type
  [mBCore : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cBCore : ∀ 𝔭, CAT0 (B 𝔭)]
  [botGt : ∀ 𝔭, MulAction ProjVarsAux (B 𝔭)]
  [iMemRules : ∀ 𝔭, IsIsometricSMul ProjVarsAux (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  limTop : ∀ 𝔭, X → B 𝔭 → ℝ
  subgroupEquiv_5 : ∀ 𝔭 (g : ProjVarsAux) x, 𝔭.SrLam R → ν 𝔭 (g • x) = g • ν 𝔭 x
  hDistBound : ∀ 𝔭 x y, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  hDistEq_3 : ∀ 𝔭 x, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 0) = radius x
  distZero : ∀ 𝔭 x, 𝔭.SrLam R → CAT0.IsGeodesicallyConcave (limTop 𝔭 x)
  valueEqZero_54 : ∀ 𝔭 x, 𝔭.SrLam R → limTop 𝔭 x (ν 𝔭 0) = 0
  natAbsEqMul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.SrLam R → limTop 𝔭 (t • x) p = t * limTop 𝔭 x p
  subgroupEquiv_6 : ∀ 𝔭 (g : ProjVarsAux) x p, 𝔭.SrLam R → limTop 𝔭 (g • x) (g • p) = limTop 𝔭 x p
  subLeDist_3 : ∀ 𝔭 x y p q, 𝔭.SrLam R → (limTop 𝔭 x p - limTop 𝔭 y p) - (limTop 𝔭 x q - limTop 𝔭 y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ 𝔭 x z, 𝔭.SrLam R → cPair x z ≤ limTop 𝔭 x (ν 𝔭 z)
  hDistBound_4 : ∀ 𝔭 x p, 𝔭.SrLam R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + radius x ^ 2 - 2 * limTop 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).SrLam R) →
    Pairwise (fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * limTop _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * limTop _ z (p a)) ≤
      -D ((APF.Ultralimits.MetricCone.box (x) (z))) + ∑ a, (𝔭 a).depth R * limTop _ ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)
  distLeE : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e
/-- 给出MetricCone的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) : MetricCone W.X := W.cone
/-- 给出MulAction的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) : MulAction ProjVarsAux W.X := W.act
/-- 给出MetricSpace的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : MetricSpace (W.B p) := W.mBCore p
/-- 给出CAT0的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : CAT0 (W.B p) := W.cBCore p
/-- 给出MulAction的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : MulAction ProjVarsAux (W.B p) := W.botGt p
/-- 给出IsIsometricSMul的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : IsIsometricSMul ProjVarsAux (W.B p) := W.iMemRules p
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 逐点定义ζ。 -/
def ζ (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
/-- 取z2A为R.n * W.κ。 -/
def z2A : ℝ := R.n * W.κ
/-- 由W.limTop构造contEqFderiv。 -/
def contEqFderiv (𝔭 : valSr) (z x : W.X) : ℝ := W.limTop 𝔭 z (W.ν 𝔭 x) - cPair x z
/-- 要求W.contEqFderiv为零。 -/
def ScalarColumnImageDepCond (𝔭 : valSr) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contEqFderiv 𝔭 z x = 0
/-- 要求Set.range。 -/
def RangeValRingCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) → W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))
/-- 要求和式恒等式。 -/
def MatIsSymmCases (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCond_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 要求R.FilterLogCond等条件同时成立。 -/
def DepLamCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCond (z α)) ∧ ∀ α < r, W.MatIsSymmCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
/-- 要求W.RangeValRingCond等条件同时成立。 -/
def ValH (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValRingCond (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.ScalarColumnImageDepCond (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatIsSymmCases (.fin P) 𝔖 w w'
/-- 汇集m、u等数据。 -/
structure CharZeroInj where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valSr.fin (u a)).SrLam R
  pairwise_disjoint_blocks : Pairwise fun a a' => (valSr.fin (u a)).LinearIndependentCond_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValBd : ∀ a, (valSr.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
/-- 以求和定义mvP4。 -/
noncomputable def CharZeroInj.mvP4 {W : LocalGeometry R} (τ : W.CharZeroInj) (x : W.X) : ℝ :=
  ∑ a, (valSr.fin (τ.u a)).depth R * W.limTop _ x (τ.pt a)
/-- 用幂运算定义bound。 -/
noncomputable def CharZeroInj.bound {W : LocalGeometry R} (τ : W.CharZeroInj) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LocalGeometry
/-- 汇集distGt、good等数据。 -/
structure DistGtValRingFilterDepth (R : UFTopUnif) (a b c : ℕ → ℕ) extends LocalGeometry R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (radius (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLocalGeometry.limTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toLocalGeometry.ValH 𝔖 P
  hMvPolyLeBound : ∀ (τ : toLocalGeometry.CharZeroInj) x, -D x + τ.mvP4 x ≤ τ.bound * radius x
  S : X → X → X → ℝ
  distBd116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPoly : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valRingEq_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valSr.fin u).SrLam R →
    (valSr.fin v').depth R = 0 → R.FilterExp2 (coeffEqSupp v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPoly v y z = (valSr.fin u).depth R * toLocalGeometry.limTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valSr.fin v).depth R = 0 → R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z = 0
  valRingEq_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valSr.inf u).SrLam R →
    R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R →
    infLog y z = (valSr.inf u).depth R * toLocalGeometry.limTop _ y (ν (.inf u) (ξ • z))
  subLeValRing : ∀ v y z y' z', R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z - tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * radius z + radius y' * dist z z')
  UnifBd : ∀ (τ : toLocalGeometry.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → existsEqNegOfNatSmul ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mvP4 y + tendstoGtMvPoly a y z₀ + tendstoGtMvPoly b y z₁ + tendstoGtMvPoly c y existsEqNegOfNatSmul + infLog y z₀ ≤
      (valSr.fin c).depth R * (radius y * (S z₀ z₁ existsEqNegOfNatSmul + radius y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mvP4 z₀) + (D z₁ - τ.mvP4 z₁) + (D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  filterLeLog : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLocalGeometry.ζ 1 (Z 0)) (toLocalGeometry.ζ 1 (Z 0 + Z 1)) (toLocalGeometry.ζ 1 (Z 1)) ^ 2))
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 汇集σ、ι等数据。 -/
structure SeparatedFamily (R : UFTopUnif) where
  σ : Type
  [finiteIndexAux_40 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hHasFDerivAtEq_2 : DecidableEq ι]
  detCol : σ → ι
  Z : σ → smVarieties
  z : σ → ℕ → ℝ
  t : ι → ℝ
  valPos5 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => detCol α = k).card ≤ 2
  hElimGt : ∀ k, R.LocMeasureCond_2 (fun α : {α // detCol α = k} => Z α) fun α => z α
  valuePos_32 : ∀ α, 0 < R.logLeRk2 (z α)
  valE2 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.FilterExp2 (coeffEqSupp (Q k)) ∧ (valSr.fin (Q k)).depth R < t k) →
    R.MeasureUniformOnCond_3 Z fun α => Q (detCol α)
/-- 给出Fintype的实例。 -/
instance (d : SeparatedFamily R) : Fintype d.σ := d.finiteIndexAux_40
/-- 给出Fintype的实例。 -/
instance (d : SeparatedFamily R) : Fintype d.ι := d.fι
/-- 给出DecidableEq的实例。 -/
instance (d : SeparatedFamily R) : DecidableEq d.ι := d.hHasFDerivAtEq_2
/-- 以求和定义smFunc。 -/
noncomputable def smFunc (d : SeparatedFamily R) (x : W.X) : ℝ :=
  ∑ k, d.t k * cPair x (W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2)
end DistGtValRingFilterDepth
/-- 用幂运算定义inlEqOne。 -/
noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
/-- 用幂运算定义depthAux_6。 -/
noncomputable def depthAux_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)
end APF.Ultralimits
end

/- P.M63356 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 用外延性验证和式恒等式。 -/
theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ m => simpa [eNNRealLeMetric, mul_assoc] using topEqMul_2 m.succ_pos t fun j => (j + 1) * κ
/-- 由整数约束推出subMemL为零。 -/
theorem subMemEqZero2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 化简后证明subMemL的上界。 -/
theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMemL (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [subMemL]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using topEqMul_2 hn t fun _ => 1
/-- 逐点验证和式恒等式。 -/
theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
/-- 由整数约束推出SubMem。 -/
theorem subMembershipAddLeAdd (n i : ℕ) : SubMem (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, subMemL (wt n (i + 1)) l ≤ subMemL (wt n i) l + 1 := fun l => by
    rw [addEqTop, subMemE]
    exact add_le_add le_rfl (subMembershipLeT n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [addEqTop, subMemE]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := subMemE3 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [subMemEqZero2 _ h]
      exact zero_le
/-- 化简后证明和式恒等式。 -/
theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeEqAdd_8 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
/-- 由多项式不等式推出和式的上界。 -/
theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := rangeEqAdd_8 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 要求R.MesUnif等条件同时成立。 -/
def GradedFam {σ : Type} [Fintype σ] (R : UFTopUnif) (Z : σ → smVarieties) : Prop := (∀ α, ∃ z, R.MesUnif (Z α) z) ∧ R.MeasureUniformOnCond_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → smVarieties}
/-- 由h.addGtLog推出GradedFam。 -/
theorem GradedFam.famAux_2 {z} (h : R.LocMeasureCond_2 Z z) : GradedFam R Z := ⟨fun α => ⟨_, h.addGtLog α⟩, h.cardCompTendsto⟩
/-- 由h.1推出Loc。 -/
theorem GradedFam.detLog (h : GradedFam R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
/-- 由h.1推出GradedFam。 -/
theorem GradedFam.comp (h : GradedFam R Z) (e : τ ↪ σ) : GradedFam R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩
/-- 分情形证明GradedFam。 -/
theorem GradedFam.mvPDvdEval [DecidableEq σ] (h : GradedFam R Z) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z) :
    GradedFam R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPDvdEval h.detLog hNeA hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
/-- 改写后证明W.X为零。 -/
theorem valEqZero4 (g : ProjVarsAux) : g • (0 : W.X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.projectiveVarieties_8, MetricCone.zero_smul', MetricCone.zero_smul']
/-- 改写后证明距离恒等式。 -/
theorem distEq_85 (g : ProjVarsAux) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distsub, MetricCone.distsub, W.mat11, W.mat11, W.mat11]
/-- 改写后证明W.K为零。 -/
theorem valueEqZero_197 (h : GradedFam R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.combEqZero]
/-- 改写后证明和式恒等式。 -/
theorem addEq_24 (h : GradedFam R Z) (a b) : W.K Z (a + b) = (APF.Ultralimits.MetricCone.box (W.K Z a) (W.K Z b)) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.add7]
/-- 改写后证明W.K恒等式。 -/
theorem combEqFamEq (h : GradedFam R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.spanEq]
/-- 改写后证明cPair恒等式。 -/
theorem matrixEqMin (h : GradedFam R Z) (a b) : cPair (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.matE95, sumEqMin]
/-- 改写后证明距离恒等式。 -/
theorem distEqMin (h : GradedFam R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]
/-- 由hc推出Continuous。 -/
theorem continuousAux_12 (h : GradedFam R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  exact hc ▸ c.continuousComb
/-- 由W.locLamGt推出W.K恒等式。 -/
theorem toEmbeddingAbsurdGt (h : GradedFam R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
/-- 用反证法证明W.K恒等式。 -/
theorem embeddingSubtypeEq {Z' : σ → smVarieties} (h : GradedFam R Z) (h' : GradedFam R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNeA
    exact hp ⟨⟨p.1, p.2, hNeA⟩, rfl⟩
  rw [W.locLamGt Z i a h.1 h.2 off, W.locLamGt Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
/-- 逐点验证W.K恒等式。 -/
theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : GradedFam R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.locLamGt Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
/-- 逐点验证W.K恒等式。 -/
theorem finCasesConvLhsGt {X Y : smVarieties} (h : GradedFam R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    (APF.Ultralimits.MetricCone.box (W.K (fun _ : Unit => X) (fun p => a (0, p.2))) (W.K (fun _ : Unit => Y) fun p => a (1, p.2))) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.addEq_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl
/-- 逐点验证W.ζ恒等式。 -/
theorem famFamEq {X z} (h : R.MesUnif X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combEqFamEq (GradedFam.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
/-- 由整数约束推出cPair恒等式。 -/
theorem matrixEq_218 (h : GradedFam R Z) (a) (α : σ) : cPair (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := topEqMul_2 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
/-- 改写后证明radius恒等式。 -/
theorem mulEq_122 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : radius (W.ζ t X) = t * √W.z2A := by
  have one : radius (W.ζ 1 X) ^ 2 = W.z2A := by
    rw [MetricCone.powEqRk]
    exact (W.matrixEq_218 (GradedFam.famAux_2 h) _ ()).trans ((topEqMul _ _).trans (one_mul _))
  rw [W.famFamEq h, MetricCone.val3, ← one, Real.sqrt_sq dist_nonneg]
/-- 由线性关系推出W.D的上界。 -/
theorem addBound_47 (x y : W.X) : W.D ((APF.Ultralimits.MetricCone.box (x) (y))) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
/-- 改写后证明W.D为零。 -/
theorem depEqOne : W.D 0 = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul2, NNReal.coe_zero, zero_mul]
/-- 用归纳法证明W.D的上界。 -/
theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MesUnif (Z α) (z α)) (hi : R.MeasureUniformOnCond_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := by
  classical
  have hZImpl : GradedFam R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.valueEqZero_197 hZImpl)).trans W.depEqOne).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.addEq_24 hZImpl, W.iteEqRightIteEqLeftGt hZImpl α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.addBound_47 _ _).trans (add_le_add (W.mulBoundAux_50 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
/-- 改写后证明所需的g存在。 -/
theorem fderivE {Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : ProjVarsAux, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.MesUnif (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.impSmulGt _ g a hf]
  exact W.impLocEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ResGeo.Loc.prodSubms fun α => l' α i).comp (f γ i)) fun γ => UFTopUnif.RealCond_2.comp hg (f γ)
end LocalGeometry
end APF.Ultralimits
end

/- P.M64188 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 由2推出depth非负。 -/
private theorem depthNonneg_3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) : 0 ≤ 𝔭.depth R := hWeightedHomogeneousComponent.2.1.filterGtLog.2
/-- 改写后证明W.contEqFderiv非负。 -/
theorem valueNonneg_101 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (z x : W.X) : 0 ≤ W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, MetricCone.matE]
  exact sub_nonneg.2 (W.matrixBound_9 𝔭 z x hWeightedHomogeneousComponent)
/-- 改写后证明W.contEqFderiv恒等式。 -/
theorem subgroupEquivMatrixEqEq {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (g : ProjVarsAux) (z x : W.X) : W.contEqFderiv 𝔭 (g • z) (g • x) = W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogeneousComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogeneousComponent, W.mat11]
/-- 改写后证明W.limTop为零。 -/
private theorem valueEqZero_242 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (p) : W.limTop 𝔭 0 p = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul 𝔭 0 0 p hWeightedHomogeneousComponent, NNReal.coe_zero, zero_mul]
/-- 化简后证明差的上界。 -/
theorem lamLeDist {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x : W.X) (p q) : W.limTop 𝔭 x p - W.limTop 𝔭 x q ≤ radius x * dist p q := by
  simpa only [W.valueEqZero_242 hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x 0 p q hWeightedHomogeneousComponent
/-- 化简后证明差的上界。 -/
theorem subLeDist_12 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x y : W.X) (p) :
    W.limTop 𝔭 x p - W.limTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.valueEqZero_54 𝔭 _ hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogeneousComponent
/-- 由线性关系推出Continuous。 -/
theorem contGt3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) : Continuous fun q : W.X × W.B 𝔭 => W.limTop 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + radius p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.subLeDist_12 hWeightedHomogeneousComponent q.1 p.1 q.2
    have h₂ := W.subLeDist_12 hWeightedHomogeneousComponent p.1 q.1 q.2
    have h₃ := W.lamLeDist hWeightedHomogeneousComponent p.1 q.2 p.2
    have h₄ := W.lamLeDist hWeightedHomogeneousComponent p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + radius p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
/-- 化简后证明W.limTop的上界。 -/
private theorem mulBoundAux_256 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x z : W.X) : W.limTop 𝔭 x (W.ν 𝔭 z) ≤ radius x * radius z := by
  simpa only [W.valueEqZero_54 𝔭 x hWeightedHomogeneousComponent, sub_zero, W.hDistEq_3 𝔭 z hWeightedHomogeneousComponent] using W.lamLeDist hWeightedHomogeneousComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
/-- 整理多项式得W.limTop恒等式。 -/
theorem powEq_77 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (t : ℝ≥0) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (t • x)) = t * radius x ^ 2 := by
  refine le_antisymm ((W.mulBoundAux_256 hWeightedHomogeneousComponent x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent))
  · rw [MetricCone.val3]
    ring
  · rw [MetricCone.matrixEq_90, MetricCone.powEqRk]
/-- 由线性关系推出W.ν恒等式。 -/
theorem distLeAntisymmEq {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {x z : W.X} (hn : radius x = radius z)
    (h : radius z ^ 2 ≤ W.limTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogeneousComponent
  rw [W.hDistEq_3 𝔭 z hWeightedHomogeneousComponent, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
/-- 由多项式不等式推出幂的上界。 -/
private theorem distLeMul8 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * radius z ^ 2 / 2) ≤ W.limTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limTop 𝔭 ((APF.Ultralimits.MetricCone.box (x) (ς • z))) (W.ν 𝔭 (t • x)) := by
  have upper := W.mulBoundAux_256 hWeightedHomogeneousComponent ((APF.Ultralimits.MetricCone.box (x) (ς • z))) (t • x)
  have box : radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) ^ 2 = radius x ^ 2 + ς ^ 2 * radius z ^ 2 + 2 * (ς * cPair x z) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow]
  have mean : radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) * radius x ≤ radius x ^ 2 + ς * cPair x z + ς ^ 2 * radius z ^ 2 / 2 := by
    nlinarith [sq_nonneg (radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) - radius x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricCone.val3] at upper
  rw [W.powEq_77 hWeightedHomogeneousComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogeneousComponent, contEqFderiv, MetricCone.mat9]
  linarith
/-- 由线性关系推出和式的上界。 -/
theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (hWeightedHomogeneousComponent : ∀ a, (𝔭 a).SrLam R)
    (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D ((APF.Ultralimits.MetricCone.box (x) (ς • z))) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * radius z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς renaming10 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWeightedHomogeneousComponent hd
  have powNeZero := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.distLeMul8 (hWeightedHomogeneousComponent a) x z (t a) ς) (depthNonneg_3 (hWeightedHomogeneousComponent a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * (t a * radius z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at powNeZero
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at powNeZero
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
/-- 由多项式不等式推出距离恒等式。 -/
theorem distEq_95 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.subLeDist_3 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWeightedHomogeneousComponent
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyyAux := h y hy y hy
  unfold contEqFderiv at hxx hxy hyx hyyAux
  have hd := MetricCone.distsub x y
  have hc := MetricCone.matE x y
  refine le_antisymm (W.hDistBound 𝔭 x y hWeightedHomogeneousComponent) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
/-- 由线性关系推出商恒等式。 -/
theorem midEq_14 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (x) (y))) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (x) (y)))) = CAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricCone.distBd5 x x y
  have right := MetricCone.distBd5 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine CAT0.pId (by norm_num) ?_ ?_
  · rw [W.distEq_95 hWeightedHomogeneousComponent h hx hm, W.distEq_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.distEq_95 hWeightedHomogeneousComponent h hm hy, W.distEq_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
/-- 改写后证明该结论。 -/
theorem boundSubsingleton {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D ((APF.Ultralimits.MetricCone.box (x) (t • z))) = W.D x + W.D (t • z)) : W.ScalarColumnImageDepCond 𝔭 S := by
  intro x hx z hz
  have bound := W.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.valueNonneg_101 hWeightedHomogeneousComponent z x)
/-- 改写后证明和式恒等式。 -/
private theorem combEqMid {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (c.comb a) (c.comb b))) := by
    rw [c.spanEq, c.add7]
  rw [eq]
  exact W.midEq_14 hWeightedHomogeneousComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
/-- 改写后证明距离的上界。 -/
theorem distLeE_3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.ScalarColumnImageDepCond 𝔭 S ∧ W.ScalarColumnImageDepCond 𝔭 S' ∧
      (∀ l, radius (y l) ≤ N) ∧ Pairwise (fun l l' => cPair (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ) (c' : CombAddEqMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x) (y l)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (y l)))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, suppE, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have opTgt := SumRangeAddComb.distLePow_18 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using suppE)
  have valuationIff_2 := SumRangeAddComb.distLePow_18 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using suppE)
  have meanA := SumRangeAddComb.distLeE_4 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.combEqMid hWeightedHomogeneousComponent hS c hc) (W.combEqMid hWeightedHomogeneousComponent hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.add7, c'.add7, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans opTgt) meanA) ?_)
  rw [dist_comm]
  exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans valuationIff_2
/-- 由多项式不等式推出距离的上界。 -/
theorem distBound_112 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x' x'' ω : W.X) (h : cPair x' ω ≤ cPair x'' ω) :
    dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (ω)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x'') (ω)))) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * radius ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (ω))) with hq'
  set q'' := W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x'') (ω))) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuationIff_2 : dist p q' ≤ radius ω + δ := by
    linarith [W.hDistBound 𝔭 x' ((APF.Ultralimits.MetricCone.box (x') (ω))) hWeightedHomogeneousComponent, MetricCone.distBound_71 x' ω]
  have hDistEqBy_20 : dist p q'' ≤ radius ω + δ := by
    linarith [W.hDistBound 𝔭 x'' ((APF.Ultralimits.MetricCone.box (x'') (ω))) hWeightedHomogeneousComponent, MetricCone.distBound_71 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, cPair x ω + radius ω ^ 2 ≤ W.limTop 𝔭 ω (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x) (ω)))) := fun x => by
    rw [MetricCone.powEqRk, MetricCone.matE]
    exact (MetricCone.hMatrixBound_8 ω x ω).trans (W.matrixBound_9 𝔭 ω _ hWeightedHomogeneousComponent)
  have hMatrixEqBy_45 : cPair x' ω + radius ω ^ 2 ≤ W.limTop 𝔭 ω (CAT0.mid q' q'') := by
    refine le_trans ?_ (W.distZero 𝔭 ω hWeightedHomogeneousComponent q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have signE : radius ω ^ 2 - dist p (CAT0.mid q' q'') ^ 2 ≤ 2 * W.contEqFderiv 𝔭 ω x' := by
    have evalBd := W.lamLeDist hWeightedHomogeneousComponent ω (CAT0.mid q' q'') p
    rw [dist_comm _ p] at evalBd
    rw [contEqFderiv, ← hp]
    nlinarith [sq_nonneg (radius ω - dist p (CAT0.mid q' q''))]
  have cn := CAT0.distBd20 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuationIff_2 2
  have hPowLePowLeftEq_4 := pow_le_pow_left₀ dist_nonneg hDistEqBy_20 2
  linarith
end LocalGeometry
end APF.Ultralimits
end

/- P.M29879 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.MeasureRealNonnegMeasureRealMono
open UFTopUnif Function
variable {R : UFTopUnif} {σ : Type}
/-- 化简后证明finInf非负。 -/
theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
/-- 改写后证明R.BelowA。 -/
theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) (u : unifOnA)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, mul127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)
/-- 由update构造mvPDvdEval。 -/
def mvPDvdEval [DecidableEq σ] (α γ : σ) (u : unifOnA) (Z : σ → smVarieties) : σ → smVarieties := update Z α (Z α + u • Z γ)
section ValuationFilterCond
variable [DecidableEq σ] {α β γ : σ}
/-- 化简后证明mvPDvdEval恒等式。 -/
theorem zEq_43 (hNeA : α ≠ γ) (u : unifOnA) (Z : σ → smVarieties) : mvPDvdEval α γ u (mvPDvdEval α γ (-u) Z) = Z := by
  simp [mvPDvdEval, hNeA.symm]
/-- 分情形证明mvPDvdEval恒等式。 -/
theorem mulEq_710 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : unifOnA) (Z : σ → smVarieties) :
    mvPDvdEval α β (-u) (mvPDvdEval β γ (-v) (mvPDvdEval α β u (mvPDvdEval β γ v Z))) = mvPDvdEval α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, mvPDvdEval, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, mvPDvdEval, update_self, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm, update_of_ne hαγ.symm]
      module
    · simp only [mvPDvdEval, update_of_ne hα, update_of_ne hβ]
variable [Fintype σ]
/-- 由线性关系推出R.LocMeasureCond_2。 -/
theorem updateAux {Z : σ → smVarieties} {s} (h : R.LocMeasureCond_2 Z s) (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s := by
  refine (updateGt_3 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNeA.symm)) ⟨1, ?_⟩).1
  refine belowAux_2 (h.addGtLog γ).finEqRk u ?_
  filter_upwards [hu, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  linarith
variable (W : LocalGeometry R) (𝔭 : valSr) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)
/-- 要求R.LocMeasureCond_2等条件同时成立。 -/
def stepCan (α γ : σ) (u : unifOnA) : Prop := ∀ Z : σ → smVarieties, R.LocMeasureCond_2 Z s →
  R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPDvdEval α γ u Z) a) = W.ν 𝔭 (W.K Z a)
variable {W 𝔭 s a}
/-- 改写后证明stepCan。 -/
theorem stepCan.dualAux_20 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : unifOnA} (hu : stepCan W 𝔭 s a α β u)
    (hu' : stepCan W 𝔭 s a α β (-u)) (hvAux : stepCan W 𝔭 s a β γ v) (hv' : stepCan W 𝔭 s a β γ (-v)) :
    stepCan W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hvAux Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← mulEq_710 hαβ hNeAux_8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩
/-- 改写后证明stepCan等条件同时成立。 -/
theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeA : α ≠ γ) (hE : W.MatIsSymmCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) :
    stepCan W 𝔭 s a α γ 𝔭.finInf ∧ stepCan W 𝔭 s a α γ (-𝔭.finInf) := by
  have habs : ∀ i, |(𝔭.finInf i : ℝ)| = 𝔭.finInf i := fun i => abs_of_nonneg (by exact_mod_cast finInfNonneg 𝔭 i)
  have step : ∀ Z, R.LocMeasureCond_2 Z s → W.ν 𝔭 (W.K (mvPDvdEval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNeA h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨updateAux h hNeA (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocMeasureCond_2 (mvPDvdEval α γ (-𝔭.finInf) Z) s :=
    updateAux h hNeA (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', zEq_43 hNeA]⟩
/-- 用归纳法证明stepCan等条件同时成立。 -/
theorem finInf_2 {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    stepCan W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ stepCan W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, stepCan W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ stepCan W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact subMembershipAddLeAdd _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end ValuationFilterCond
/-- 用归纳法证明指数的上界。 -/
theorem finInfLeExp {W : LocalGeometry R} {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendstoFilter.eventually_ge_atTop 1] with i h₁ h₂ hJA
    have h0 : (0 : ℝ) ≤ 𝔭.finInf i := by exact_mod_cast finInfNonneg 𝔭 i
    have h₃ : 𝔭.finInf i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJA
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁
end APF.Ultralimits.MeasureRealNonnegMeasureRealMono
end
