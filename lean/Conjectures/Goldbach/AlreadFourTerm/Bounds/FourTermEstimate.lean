import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlreadFourTerm.Bounds.SeparableEstimate
import Conjectures.Goldbach.AlreadFourTerm.Bounds.DegreeElimination
import Conjectures.Goldbach.AlreadFourTerm.Abc.FieldGenerators
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Geometry.CenterMaxima
import Conjectures.Goldbach.AlreadFourTerm.Geometry.ValuationPolynomials2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.DerivativeComparison2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.DifferentialOrders2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.WronskianOrders2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.DirectionalSymbols2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalCancellation
import Conjectures.Goldbach.AlreadFourTerm.Geometry.LogarithmicDerivatives
import Conjectures.Goldbach.AlreadFourTerm.Geometry.OrderConstraints
import Conjectures.Goldbach.AlreadFourTerm.Geometry.PowerOfTwoOrders4
import Conjectures.Goldbach.AlreadFourTerm.Geometry.RationalFunctionValuations2
import Conjectures.Goldbach.AlreadFourTerm.Geometry.ResidueUnitBounds
import Conjectures.Goldbach.AlreadFourTerm.Geometry.SymbolPermutation
import Conjectures.Goldbach.AlreadFourTerm.Geometry.TwoAdicUniformBounds4
import Conjectures.Goldbach.AlreadFourTerm.Geometry.WronskianRatios
import Conjectures.Goldbach.AlreadFourTerm.Curve.Genus
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBridge
import Conjectures.Goldbach.AlreadFourTerm.Bounds.AuxiliaryPolynomial2
import Conjectures.Goldbach.AlreadFourTerm.Bounds.ExceptionalHeight
import Conjectures.Goldbach.AlreadFourTerm.Bounds.GroundFieldDescent
import Conjectures.Goldbach.AlreadFourTerm.Bounds.PlaneCurveIrreducibility
import Conjectures.Goldbach.AlreadFourTerm.Bounds.PolynomialExceptionalSet2
import Conjectures.Goldbach.AlreadFourTerm.Bounds.ProjectionHeight
import Conjectures.Goldbach.AlreadFourTerm.Abc.NumberFieldAbc
import Conjectures.Goldbach.AlreadFourTerm.Higher.EffectiveVojta



/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-!
# 四项幂和式的高度界

令 sᵢ 为第 i 个系数乘坐标的 N 次幂。首先在四个 sᵢ 都非零时控制 s 的射影高度。
低亏格曲线的函数域分类与有效 Vojta 不等式把问题分成一般情形和八次幂例外情形。
例外情形用参数曲线上的三次多项式与有限素位计数单独处理。
最后将 s 的高度估计转成原坐标的估计。有一项为零时，另三项可重新分成四个非零项。
每节列出 project-12/src 中对应的原始模块。以下声明旁的原名用于查对该模块中的证明。
-/

/-! ## 域嵌入、本原元及合成域的判别式 -/

/- P.M57434 · PolynomialValueRadicals.AddGt -/
section
namespace Arithmetic.LevelSeven.Field
open NumberField Module IntermediateField
/-- 将有效 Vojta 不等式按本节的高度、例外多项式与计数函数展开。（原名 w957207） -/
theorem transferVojtaEstimate {e C} (h: V.w618655.w302033 e C): w302033 e C := h
/-- 将可分多项式的根基估计改写为本节使用的形式。（原名 w786419） -/
theorem transferPolynomialRadical {A} (h: Corollaries.w295008 A): w295008 A := h
/-- 用域嵌入定义代数结构，得到归一化高度在扩域下不变。（原名 w422680） -/
theorem normalizedHeightPreserved: w583472 := fun _ _ _ _ _ _ i x => letI := i.toAlgebra; Corollaries.w428660 x
/-- 选整的本原元。有限素位没有贡献，无穷素位由所有共轭的最大绝对值控制。（原名 w966467） -/
theorem existsPrimitiveElementOfBoundedHeight (F: Type) [Field F] [NumberField F]: ∃ θ: F, ℚ⟮θ⟯ = ⊤ ∧
    ht θ ≤ 2*(finrank ℚ F+1)*(1+Real.log |(discr F: ℝ)|) := by
  obtain ⟨θ, h, b⟩ := intermediateFieldEqHouse_2 F
  refine ⟨θ, h, le_trans ?_ (logBound_408 _ _ _ (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)) b)⟩
  have fin (w: FinitePlace F): Real.posLog (w (θ: F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _), ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal θ
  have sum: (∑ v: InfinitePlace F, (v.mult: ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq, div_le_iff₀' (by exact_mod_cast finrank_pos), ← sum, Finset.sum_mul]
  simp only [fin, finsum_zero, add_zero]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Real.posLog_eq_log_max_one (apply_nonneg w _)]
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  rw [← w.norm_embedding_eq]
  exact norm_le_pi_norm (canonicalEmbedding F θ) w.embedding
/-- 取两个本原元在代数闭包中的像。把合成域的次数和生成元高度代入判别式界。（原名 w953249） -/
theorem compositumDiscriminantEstimate {G: ℕ → ℕ} (hG: Monotone G) (h: Corollaries.Curves.w171614 G) :
    w342707 fun m => G m*(2*m+3) := by
  intro m F E _ _ _ _ hm
  have emb: ∀ (F: Type) [Field F] [NumberField F], finrank ℚ F ≤ m → ∃ (i: F →ₐ[ℚ] AlgebraicClosure ℚ) (θ: F),
      i.fieldRange = ℚ⟮i θ⟯ ∧ finrank ℚ ℚ⟮i θ⟯ = finrank ℚ F ∧ 0 ≤ Real.log |(discr F: ℝ)| ∧
      ht θ ≤ 2*(m+1)*(1+Real.log |(discr F: ℝ)|) := fun F _ _ le => by
    obtain ⟨θ, t, b⟩ := existsPrimitiveElementOfBoundedHeight F
    have l: 0 ≤ Real.log |(discr F: ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have e: (IsAlgClosed.lift: F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange = ℚ⟮IsAlgClosed.lift (R := ℚ) θ⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← t, adjoin_map, Set.image_singleton]
    exact ⟨_, θ, e, e ▸ (AlgEquiv.ofInjectiveField _).toLinearEquiv.finrank_eq.symm, l, b.trans (by gcongr)⟩
  obtain ⟨i, a, hL0, w845117, li, bi⟩ := emb F ((Nat.le_mul_of_pos_right _ finrank_pos).trans hm)
  obtain ⟨j, b, hL1, w732350, w526082, hL2⟩ := emb E ((Nat.le_mul_of_pos_left _ finrank_pos).trans hm)
  let M := ℚ⟮i a, j b⟯
  have: FiniteDimensional ℚ M := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have: NumberField M := {}
  have sup: M = ℚ⟮i a⟯ ⊔ ℚ⟮j b⟯ := by rw [← adjoin_union]; rfl
  let i' : F →+* M := i.toRingHom.codRestrict M fun x => (sup ▸ le_sup_left: ℚ⟮i a⟯ ≤ M) (hL0 ▸ ⟨x, rfl⟩)
  let j' : E →+* M := j.toRingHom.codRestrict M fun x => (sup ▸ le_sup_right: ℚ⟮j b⟯ ≤ M) (hL1 ▸ ⟨x, rfl⟩)
  have deg: finrank ℚ M ≤ m := by rw [sup]; exact (finrank_sup_le _ _).trans (by rwa [w845117, w732350])
  have gen: adjoin ℚ ({i' a, j' b}: Set M) = ⊤ :=
    lift_injective M (by rw [lift_adjoin, lift_top, Set.image_pair]; rfl)
  have m0: (0: ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨M, _, ‹_›, i', j', deg, ((h M).1 _ (2*(m+1)*(1+Real.log |(discr F: ℝ)| + Real.log |(discr E: ℝ)|))
    gen (by positivity) ?_).trans ?_⟩
  · rintro x (rfl | rfl)
    · exact (normalizedHeightPreserved _ _ i' a).trans_le (bi.trans (by nlinarith))
    · exact (normalizedHeightPreserved _ _ j' b).trans_le (hL2.trans (by nlinarith))
  · push_cast
    rw [mul_assoc (G m: ℝ)]
    exact mul_le_mul (by exact_mod_cast hG deg) (by nlinarith) (by positivity) (Nat.cast_nonneg _)
end Arithmetic.LevelSeven.Field
end

/-! 把亏格界、局部阶数与八次幂分类合并为函数域上的结论。 -/

/- P.M07758 · DirectionalValuations.CurvesLevelSeven -/
section
namespace Arithmetic.FourTermBounds
section Curves
open Polynomial Corollaries Arithmetic.PadicValuationGraphs
/-- 将二次扩张的曲线条件化为关于第二个变量次数为二的多项式条件。（原名 w974215） -/
theorem quadraticExtensionCriterion (h: Curves.w500844): CharZeroTrdegCondition := by
  intro k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩
  have hn: (X^2 - C f: k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C f
  exact (h k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2
/-- 用曲线的亏格估计及二次扩张的条件建立二元多项式判据。（原名 w213923） -/
theorem genusBound: BinaryPolynomialNatDegreeCondition :=
  have h := Curves.w562601 Curves.w165410 Curves.v394382 (Curves.w836144 Curves.v394382)
  w932223 h.2 (quadraticExtensionCriterion h.1)
end Curves
section LevelSeven
open Arithmetic.LevelSeven
/-- 收集对数导数行列式在各素位的局部估计。（原名 v807956） -/
theorem detLog: Loc :=
  have a: w851393 := ⟨w624800, w042869, w265259 w042869, w674163⟩
  have s := w532855 a
  ⟨a, s, w066998 a s, w902381 a s, w637542 a s (w902381 a s), w658012 a s⟩
/-- 将局部估计组合为极大方向上的赋值条件。（原名 w672876） -/
theorem maximalPlaceConditions: placeMax :=
  ⟨detLog, w462490 detLog, w187349 detLog, w665436 detLog, w104608 detLog,
    w575437 detLog.2.1 (w462490 detLog) (w187349 detLog) (w665436 detLog) (w104608 detLog),
    w092160, w814078, w881148, w869680⟩
/-- 用极大方向的赋值条件控制微分的阶数。（原名 w601307） -/
theorem differentialOrderEstimate: w200138 :=
  w278134 (w846919 maximalPlaceConditions) (w938968 maximalPlaceConditions (w335994 detLog)) (w041813 maximalPlaceConditions)
    (w249786 maximalPlaceConditions) (w339646 maximalPlaceConditions w395085) (w768261 maximalPlaceConditions w395085)
/-- 对四个互素多项式的非退化零和式，七重整除条件迫使辅助次数与亏损之和至少为十四。（原名 w316019） -/
theorem polynomialBound: w216952 :=
  w316286 (w240650 (FourTermSeventhPowers.w279672 FourTermSeventhPowers.padicAlgCl_7) w234427 maximalPlaceConditions)
end LevelSeven
open Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers in
/-- 把低亏格边界模型的结论化为代数闭域上的八次幂表示。（原名 w204912） -/
theorem classifyEighthPowers: CharZeroIsAlgClosedCondition_33 :=
  notOrHc genusBound Arithmetic.SubIffFamCondition.boundary_model
    FourTermEighthPowers.mulLeOne_8 FourTermEighthPowers.w228319 Arithmetic.SubIffFamCondition.boundary_box
open Arithmetic.PadicValuationGraphs Arithmetic.FourTermFunctionFields in
/-- 函数域亏格至多为一时，若有超越的坐标比且各阶数为零或至少七，则得到八次幂例外情形。（原名 w171888） -/
theorem functionFieldBound: w598138 :=
  w444206 genusBound polynomialBound
    (w685646 FourTermSeventhPowers.padicAlgCl_7 (unfoldModel padicAlgClNatDegree) regCanon_2 Arithmetic.SubIffFamCondition.sigmaAndRegCanon Arithmetic.SubIffFamCondition.curvesInProof_6
      (w488572 baseSubalgebra LevelSeven.gIdentityValue LevelSeven.w823902))
    (w465234 LevelSeven.w907515 w610319 maximalPlaceConditions differentialOrderEstimate (w422528 maximalPlaceConditions differentialOrderEstimate) w440416
      (w868370 w818691 w624849 w389668 w440416))
    LevelSeven.DegreeBounds.w955548 classifyEighthPowers
end Arithmetic.FourTermBounds
end

/-! ## 八次幂例外情形的参数化、下降和局部阶数

写 W = 2X/(X+1)²。四个齐次坐标先决定 W 的两个多项式值。
若恢复 W 的分母不为零，就可从基域中取出 W，再分析 X 和 Y 是否属于基域。
-/


/- P.M38354 · PlaneOcticHeights.ExpInjWithZero -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open NumberField IsDedekindDomain TwoAdicEighthPowers
open Classical Height Module
namespace OcticParameters
/-- 八次幂例外情形的四个齐次坐标，公共非零倍数不影响射影高度。（原名 w582710） -/
def octicPoint {R : Type} [CommRing R] (X Y : R) : Fin 4 → R :=
  ![2 * X ^ 4 * Y ^ 2, 2 * Y ^ 2, -(Y ^ 4 * (X + 1) ^ 4), -((X + 1) ^ 4)]
/-- 参数曲线由两个平方因子的乘积等于两倍参数之积定义。（原名 w915440） -/
def parameterRelation {R : Type} [CommRing R] (X Y : R) : Prop := (X + 1) ^ 2 * (Y + 1) ^ 2 = 2 * X * Y
/-- 从坐标比恢复辅助变量所需的分母因子之积。（原名 Lw） -/
def descentPolynomial {R : Type} [CommRing R] (W : R) : R := (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1)
/-- 在指定集合以外，首坐标相对局部最大坐标的零点阶数不能为八。（原名 w888211） -/
def excludesOrderEight {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (t : Fin 4 → F) : Prop :=
  ∀ v ∉ S, v.valuation F (t 0) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (t j)
/-- 把平方和关系取四次幂，再用四次根条件消去辅助常数。（原名 w614532） -/
theorem fourthPowerOfSquareSum {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) : (A ^ 2 + B ^ 2) ^ 4 = 2 * C ^ 4 * E ^ 4 := by
  linear_combination ((A ^ 2 + B ^ 2) ^ 3 + (A ^ 2 + B ^ 2) ^ 2 * (α * C * E)
    + (A ^ 2 + B ^ 2) * (α * C * E) ^ 2 + (α * C * E) ^ 3) * h1 + C ^ 4 * E ^ 4 * hα
/-- 相乘两条平方和关系并平方，得到参数曲线所需的乘积恒等式。（原名 w953553） -/
theorem productOfSquaredRelations {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    (A ^ 2 + B ^ 2) ^ 2 * (C ^ 2 + E ^ 2) ^ 2 = 2 * A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2 := by
  linear_combination ((A ^ 2 + B ^ 2) * (C ^ 2 + E ^ 2) + α ^ 2 * A * B * C * E)
    * ((C ^ 2 + E ^ 2) * h1 + α * C * E * h2) + (A * B * C * E) ^ 2 * hα
/-- 在各项非零时，用两个平方比和一个比例因子给出八次幂表示的参数化。（原名 w589633） -/
theorem parametrizeOctic (K : Type) [Field K] [CharZero K] (u : Fin 4 → K) (hu : ∀ j, u j ≠ 0) (h : BoxCondition_2 u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), X ≠ 0 ∧ Y ≠ 0 ∧ lam ≠ 0 ∧ parameterRelation X Y ∧
      ∀ j, u (σ j) = lam * octicPoint X Y j := by
  obtain ⟨σ, α, A, B, C, E, hα, w808654, w853627, w067852, w957510, h1, h2⟩ := h
  have hA : A ≠ 0 := by
    rintro rfl; exact hu (σ 0) (by linear_combination -w808654)
  have hB : B ≠ 0 := by
    rintro rfl; exact hu (σ 1) (by linear_combination -w853627)
  have hC : C ≠ 0 := by
    rintro rfl; exact hu (σ 2) (by linear_combination w067852)
  have hE : E ≠ 0 := by
    rintro rfl; exact hu (σ 3) (by linear_combination w957510)
  have h4 := fourthPowerOfSquareSum α A B C E hα h1
  have hg := productOfSquaredRelations α A B C E hα h1 h2
  refine ⟨σ, (A / B) ^ 2, (C / E) ^ 2, B ^ 8 / (2 * ((C / E) ^ 2) ^ 2),
    by positivity, by positivity,
    div_ne_zero (pow_ne_zero _ hB) (mul_ne_zero two_ne_zero (by positivity)), ?_, ?_⟩
  · unfold parameterRelation
    field_simp
    linear_combination hg
  · intro j
    fin_cases j
    · simp only [octicPoint]
      simp
      rw [← w808654]
      field_simp
    · simp only [octicPoint]
      simp
      rw [← w853627]
      field_simp
    · simp only [octicPoint]
      simp
      rw [← neg_eq_iff_eq_neg.mpr w067852]
      field_simp
      linear_combination h4
    · simp only [octicPoint]
      simp
      rw [← neg_eq_iff_eq_neg.mpr w957510]
      field_simp
      linear_combination h4
/-- 第二个参数非零时，参数曲线的第一个参数不能是负一。（原名 w722198） -/
theorem firstParameterAddOneNeZero {K : Type} [Field K] [CharZero K] (X Y : K) (hY : Y ≠ 0) (hG : parameterRelation X Y) : X + 1 ≠ 0 := by
  intro h
  have hX : X = -1 := by linear_combination h
  unfold parameterRelation at hG
  rw [hX] at hG
  have : (2 : K) * Y = 0 := by linear_combination hG
  rcases mul_eq_zero.1 this with h2 | h2
  · exact two_ne_zero h2
  · exact hY h2
/-- 用齐次坐标的两两乘积之比恢复辅助变量的四次幂。（原名 w176884） -/
theorem fourthPowerFromCoordinates {K : Type} [Field K] (X Y lam : K) (hY : Y ≠ 0) (hl : lam ≠ 0)
    (hX1 : X + 1 ≠ 0) :
    4 * (lam * octicPoint X Y 0) * (lam * octicPoint X Y 1) / ((lam * octicPoint X Y 2) * (lam * octicPoint X Y 3)) =
      (2 * X / (X + 1) ^ 2) ^ 4 := by
  simp only [octicPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring
/-- 再用前两项之和的平方恢复同一变量的三次多项式值。（原名 w204399） -/
theorem cubicFromCoordinates {K : Type} [Field K] [CharZero K] (X Y lam : K) (hY : Y ≠ 0)
    (hl : lam ≠ 0) (hX1 : X + 1 ≠ 0) :
    ((2 * X / (X + 1) ^ 2) ^ 4 + 4 - (lam * octicPoint X Y 0 + lam * octicPoint X Y 1) ^ 2 /
        ((lam * octicPoint X Y 2) * (lam * octicPoint X Y 3))) / 4 =
      2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
        4 * (2 * X / (X + 1) ^ 2) := by
  simp only [octicPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring
/-- 所得四次幂和三次多项式值在分母非零处唯一确定辅助变量。（原名 w204871） -/
theorem recoverAuxiliaryParameter {K : Type} [Field K] [CharZero K] (W c r : K) (hr : r = W ^ 4)
    (hc : c = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W) (hL : descentPolynomial W ≠ 0) :
    W = -(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64) := by
  have h4 : (2 * c ^ 2 - 40 * c + 34 * r + 64) = 4 * descentPolynomial W := by
    subst hr hc; unfold descentPolynomial; ring
  have w713276 : (2 * c ^ 2 - 40 * c + 34 * r + 64) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (by norm_num) hL
  rw [eq_div_iff w713276]
  subst hr hc
  ring
/-- 当四个坐标都来自基域时，辅助变量也来自基域，除非它是分母多项式的根。（原名 w855911） -/
theorem descendAuxiliaryParameter {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : parameterRelation X Y) (hF : ∀ j, lam * octicPoint X Y j ∈ Set.range ι) :
    2 * X / (X + 1) ^ 2 ∈ Set.range ι ∨ descentPolynomial (2 * X / (X + 1) ^ 2) = 0 := by
  have hX1 := firstParameterAddOneNeZero X Y hY hG
  obtain ⟨s0, h0⟩ := hF 0
  obtain ⟨s1, h1⟩ := hF 1
  obtain ⟨s2, h2⟩ := hF 2
  obtain ⟨w624511, h3⟩ := hF 3
  by_cases hL : descentPolynomial (2 * X / (X + 1) ^ 2) = 0
  · exact Or.inr hL
  left
  obtain ⟨r, hr⟩ : ∃ r : F, ι r = (2 * X / (X + 1) ^ 2) ^ 4 :=
    ⟨4 * s0 * s1 / (s2 * w624511), by
      simp only [map_div₀, map_mul, map_ofNat, h0, h1, h2, h3]
      exact fourthPowerFromCoordinates X Y lam hY hl hX1⟩
  obtain ⟨c, hc⟩ : ∃ c : F, ι c = 2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
      4 * (2 * X / (X + 1) ^ 2) :=
    ⟨(r + 4 - (s0 + s1) ^ 2 / (s2 * w624511)) / 4, by
      simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat, h0, h1, h2, h3, hr]
      exact cubicFromCoordinates X Y lam hY hl hX1⟩
  refine ⟨-(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64), ?_⟩
  simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat, hr, hc]
  exact (recoverAuxiliaryParameter _ _ _ rfl rfl hL).symm
/-- 若非零元素与其倒数之和及其四次幂均在基域中，该元素可下降，或为八次单位根。（原名 w759405） -/
theorem descendFromTraceAndFourthPower {F K : Type} [Field F] [Field K] (ι : F →+* K) (Z : K) (w512847 : Z ≠ 0)
    (he : Z + Z⁻¹ ∈ Set.range ι) (h4 : Z ^ 4 ∈ Set.range ι) : Z ∈ Set.range ι ∨ Z ^ 8 = 1 := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h4
  have h2 : Z ^ 2 = ι a * Z - 1 := by
    rw [ha]; field_simp; ring
  have w110434 : Z ^ 4 = (ι a ^ 3 - 2 * ι a) * Z - ι a ^ 2 + 1 := by
    linear_combination (Z ^ 2 + ι a * Z + ι a ^ 2 - 1) * h2
  by_cases hc : ι a ^ 3 - 2 * ι a = 0
  · right
    linear_combination (Z ^ 4 + (ι a ^ 3 - 2 * ι a) * Z + (1 - ι a ^ 2)) * w110434 +
      ((ι a ^ 3 - 2 * ι a) * Z ^ 2 + 2 * (1 - ι a ^ 2) * Z + ι a) * hc
  · left
    have hc' : ι a * ι a * ι a - (ι a + ι a) ≠ 0 := by
      intro h; apply hc; linear_combination h
    refine ⟨(b + a * a - 1) / (a * a * a - (a + a)), ?_⟩
    rw [map_div₀]
    simp only [map_sub, map_add, map_mul, map_one, hb]
    rw [div_eq_iff hc']
    linear_combination w110434
/-- 分别将倒数和与四次幂判据用于两个参数。（原名 w941812） -/
theorem descendBothParameters {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : parameterRelation X Y) (hF : ∀ j, lam * octicPoint X Y j ∈ Set.range ι)
    (hW : 2 * X / (X + 1) ^ 2 ∈ Set.range ι) :
    (X ∈ Set.range ι ∨ X ^ 8 = 1) ∧ (Y ∈ Set.range ι ∨ Y ^ 8 = 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hX1 : X + 1 ≠ 0 := by
    intro h
    have hg := hG
    unfold parameterRelation at hg
    rw [h] at hg
    have h0 : 2 * X * Y = 0 := by rw [← hg]; ring
    simp [hX, hY] at h0
  obtain ⟨w, hw⟩ := hW
  obtain ⟨a0, h0⟩ := hF 0
  obtain ⟨a1, h1⟩ := hF 1
  obtain ⟨a2, h2'⟩ := hF 2
  obtain ⟨a3, h3⟩ := hF 3
  simp only [octicPoint] at h0 h1 h2' h3
  simp at h0 h1 h2' h3
  constructor
  · apply descendFromTraceAndFourthPower ι X hX
    · refine ⟨2 / w - 2, ?_⟩
      rw [map_sub, map_div₀, hw, map_ofNat]
      field_simp
      ring
    · refine ⟨a0 / a1, ?_⟩
      rw [map_div₀, h0, h1]
      field_simp
  · apply descendFromTraceAndFourthPower ι Y hY
    · refine ⟨w - 2, ?_⟩
      rw [map_sub, hw, map_ofNat]
      field_simp
      unfold parameterRelation at hG
      linear_combination -hG
    · refine ⟨a2 / a3, ?_⟩
      rw [map_div₀, h2', h3]
      field_simp
/-- 常数项非零的多项式只有有限多个根。（原名 w979467） -/
theorem finiteRootsOfNonzeroConstantTerm {K : Type} [Field K] (q : Polynomial K) (h : q.eval 0 ≠ 0) :
    {x : K | q.eval x = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (fun h0 => h (by rw [h0, Polynomial.eval_zero]))
/-- 常数项非零时，二次方程的解集有限。（原名 w427703） -/
theorem finiteQuadraticSolutions {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    {x : K | a * x ^ 2 + b * x + c = 0}.Finite := by
  refine (finiteRootsOfNonzeroConstantTerm (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c) (by simpa using hc)).subset ?_
  intro x hx
  simpa using hx
/-- 分解分母多项式为三个二次因子，得到有限根集。（原名 w674584） -/
theorem finiteDescentRoots (K : Type) [Field K] [CharZero K] : {w : K | descentPolynomial w = 0}.Finite := by
  refine (finiteRootsOfNonzeroConstantTerm ((Polynomial.X ^ 2 + Polynomial.C 2) *
    (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 8) *
    (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1))
    (by norm_num)).subset ?_
  intro w hw
  simpa [descentPolynomial] using hw
/-- 八次单位根集是非零多项式的根集。（原名 w076571） -/
theorem finiteEighthRootsOfUnity (K : Type) [Field K] : {x : K | x ^ 8 = 1}.Finite := by
  refine (finiteRootsOfNonzeroConstantTerm (Polynomial.X ^ 8 - Polynomial.C 1) (by simp)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx]
/-- 参数下降失败的三个例外分支均给出有限多个参数对。（原名 w283753） -/
theorem finiteExceptionalParameterPairs (K : Type) [Field K] [CharZero K] :
    {p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ parameterRelation p.1 p.2 ∧
      (descentPolynomial (2 * p.1 / (p.1 + 1) ^ 2) = 0 ∨ p.1 ^ 8 = 1 ∨ p.2 ^ 8 = 1)}.Finite := by
  have hR := finiteDescentRoots K
  have hU := finiteEighthRootsOfUnity K
  have hU' : {x : K | x ^ 8 = 1 ∧ x ≠ -1}.Finite := hU.subset (fun x hx => hx.1)
  have w221876 : ∀ w : K, w ∈ {w : K | descentPolynomial w = 0} → w ≠ 0 := by
    intro w hw h0
    rw [Set.mem_ofPred_eq, h0] at hw
    norm_num [descentPolynomial] at hw
  have hsq : ∀ y : K, y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1} → (y + 1) ^ 2 ≠ 0 := by
    intro y hy
    refine pow_ne_zero 2 (fun h => hy.2 ?_)
    linear_combination h
  have hA : ((⋃ w ∈ {w : K | descentPolynomial w = 0}, {x : K | w * x ^ 2 + (2 * w - 2) * x + w = 0}) ∪
      {x : K | x ^ 8 = 1} ∪ ⋃ y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {x : K | (y + 1) ^ 2 * x ^ 2 + (2 * (y + 1) ^ 2 - 2 * y) * x + (y + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w hw => finiteQuadraticSolutions _ _ _ (w221876 w hw)).union hU).union
      (hU'.biUnion fun y hy => finiteQuadraticSolutions _ _ _ (hsq y hy))
  have hB : ((⋃ w ∈ {w : K | descentPolynomial w = 0}, {y : K | 1 * y ^ 2 + (2 - w) * y + 1 = 0}) ∪
      {y : K | y ^ 8 = 1} ∪ ⋃ x ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {y : K | (x + 1) ^ 2 * y ^ 2 + (2 * (x + 1) ^ 2 - 2 * x) * y + (x + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w _ => finiteQuadraticSolutions _ _ _ one_ne_zero).union hU).union
      (hU'.biUnion fun x hx => finiteQuadraticSolutions _ _ _ (hsq x hx))
  refine (hA.prod hB).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hc⟩
  simp only at hx hy hG hc
  unfold parameterRelation at hG
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hy1 : y + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hW : 2 * x / (x + 1) ^ 2 * (x + 1) ^ 2 = 2 * x := div_mul_cancel₀ _ (pow_ne_zero 2 hx1)
  rw [Set.mem_prod]
  rcases hc with hL | w376869 | w376869
  · refine ⟨Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion (x := 2 * x / (x + 1) ^ 2)
      hL ?_)), Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion
      (x := 2 * x / (x + 1) ^ 2) hL ?_))⟩
    · simp only [Set.mem_ofPred_eq]
      linear_combination hW
    · simp only [Set.mem_ofPred_eq]
      have h' : (x + 1) ^ 2 * (1 * y ^ 2 + (2 - 2 * x / (x + 1) ^ 2) * y + 1) = 0 := by
        linear_combination hG - y * hW
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hx1)
  · refine ⟨Set.mem_union_left _ (Set.mem_union_right _ w376869), Set.mem_union_right _
      (Set.mem_biUnion (x := x) ⟨w376869, fun h => hx1 (by rw [h]; ring)⟩ ?_)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG
  · refine ⟨Set.mem_union_right _
      (Set.mem_biUnion (x := y) ⟨w376869, fun h => hy1 (by rw [h]; ring)⟩ ?_),
      Set.mem_union_left _ (Set.mem_union_right _ w376869)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG
/-- 复合坐标置换时，两个比例因子相乘。（原名 w526355） -/
theorem composeScaledPermutations {F : Type} [Field F] (s : Fin 4 → F) (π τ : Equiv.Perm (Fin 4))
    (c k x y x' y' : F) (hs : ∀ j, s (π j) = c * octicPoint x y j)
    (hτ : ∀ j, octicPoint x y (τ j) = k * octicPoint x' y' j) :
    ∀ j, s ((π * τ) j) = (c * k) * octicPoint x' y' j := by
  intro j
  rw [Equiv.Perm.mul_apply, hs, hτ, mul_assoc]
/-- 互换前两个坐标对应于第一个参数取倒数和整体缩放。（原名 w421788） -/
theorem swapFirstPair {F : Type} [Field F] (x y : F) (hx : x ≠ 0) :
    ∀ j, octicPoint x y (Equiv.swap 0 1 j) = x ^ 4 * octicPoint x⁻¹ y j := by
  intro j
  fin_cases j <;> simp [octicPoint, Equiv.swap_apply_of_ne_of_ne] <;> field_simp <;> ring
/-- 第一个非零参数取倒数仍满足参数关系。（原名 w297564） -/
theorem invertFirstParameter {F : Type} [Field F] (x y : F) (hx : x ≠ 0) (hG : parameterRelation x y) :
    parameterRelation x⁻¹ y := by
  unfold parameterRelation at hG ⊢
  have h : x⁻¹ + 1 = (x + 1) * x⁻¹ := by field_simp; ring
  rw [h, mul_pow, mul_right_comm, hG]
  field_simp
/-- 交换两对坐标对应于交换参数并调整公共因子。（原名 w728400） -/
theorem exchangePairs {F : Type} [Field F] (x y : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hx1 : x + 1 ≠ 0) (hG : parameterRelation x y) :
    ∀ j, octicPoint x y ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j) =
      (-(x + 1) ^ 4 / (2 * x ^ 2)) * octicPoint y x j := by
  unfold parameterRelation at hG
  intro j
  fin_cases j <;> simp [octicPoint, Equiv.swap_apply_of_ne_of_ne, Equiv.Perm.mul_apply] <;> field_simp
  all_goals linear_combination (-((x + 1) ^ 2 * (y + 1) ^ 2 + 2 * x * y)) * hG
/-- 参数方程关于两个参数对称。（原名 w745372） -/
theorem exchangeParameters {F : Type} [Field F] (x y : F) (hG : parameterRelation x y) : parameterRelation y x := by
  unfold parameterRelation at hG ⊢
  linear_combination hG
/-- 由交换和取倒数把指定坐标移到首位，同时保持参数表示。（原名 w844718） -/
theorem moveIndexToFirst {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (c x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hG : parameterRelation x y)
    (hs : ∀ j, s (σ j) = c * octicPoint x y j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ parameterRelation x' y' ∧
      ∀ j, s (π j) = c * octicPoint x' y' j := by
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold parameterRelation at hG
    rw [← hG, h]
    ring
  have hk : (-(x + 1) ^ 4 / (2 * x ^ 2)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hx1)) (mul_ne_zero h2 (pow_ne_zero _ hx))
  have w874173 := composeScaledPermutations s σ _ c _ x y y x hs (exchangePairs x y h2 hx hx1 hG)
  obtain ⟨k, rfl⟩ : ∃ k, σ k = i := ⟨σ.symm i, by simp⟩
  fin_cases k
  · exact ⟨σ, c, x, y, rfl, hc, hx, hy, hG, hs⟩
  · exact ⟨σ * Equiv.swap 0 1, c * x ^ 4, x⁻¹, y, by simp, mul_ne_zero hc (pow_ne_zero _ hx),
      inv_ne_zero hx, hy, invertFirstParameter x y hx hG,
      composeScaledPermutations s σ _ c _ x y x⁻¹ y hs (swapFirstPair x y hx)⟩
  · exact ⟨_, _, y, x, by simp [Equiv.swap_apply_of_ne_of_ne], mul_ne_zero hc hk, hy, hx,
      exchangeParameters x y hG, w874173⟩
  · exact ⟨_, _, y⁻¹, x, by simp [Equiv.swap_apply_of_ne_of_ne],
      mul_ne_zero (mul_ne_zero hc hk) (pow_ne_zero _ hy), inv_ne_zero hy, hx,
      invertFirstParameter y x hy (exchangeParameters x y hG),
      composeScaledPermutations s _ _ _ _ y x y⁻¹ x w874173 (swapFirstPair y x hy)⟩
/-- 参数下降后，利用一个非零坐标求出基域中的比例因子，再排列坐标。（原名 w438109） -/
theorem descendWithChosenIndex {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (x y : F) (lam : K) (hx : x ≠ 0) (hy : y ≠ 0) (hl : lam ≠ 0)
    (hG : parameterRelation (ι x) (ι y)) (hs : ∀ j, ι (s (σ j)) = lam * octicPoint (ι x) (ι y) j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ parameterRelation x' y' ∧
      ∀ j, s (π j) = c * octicPoint x' y' j := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' := congrArg ι h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  have hι : Function.Injective ι := ι.injective
  have hG' : parameterRelation x y := by
    unfold parameterRelation at hG ⊢
    apply hι
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    exact hG
  have w428092 : ∀ j, ι (octicPoint x y j) = octicPoint (ι x) (ι y) j := by
    intro j
    have w163831 : ι 2 = 2 := map_ofNat ι 2
    fin_cases j <;> simp [octicPoint, w163831]
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold parameterRelation at hG'
    rw [← hG', h]
    ring
  have h3 : octicPoint x y 3 ≠ 0 := by
    simp [octicPoint, hx1]
  have w605702 : lam = ι (s (σ 3) / octicPoint x y 3) := by
    rw [map_div₀, hs 3, w428092, mul_div_assoc, div_self, mul_one]
    rw [← w428092]
    exact (map_ne_zero ι).2 h3
  have hsF : ∀ j, s (σ j) = s (σ 3) / octicPoint x y 3 * octicPoint x y j := by
    intro j
    apply hι
    rw [map_mul, ← w605702, w428092, hs j]
  have hc : s (σ 3) / octicPoint x y 3 ≠ 0 := by
    intro h
    apply hl
    rw [w605702, h, map_zero]
  exact moveIndexToFirst h2 s σ _ x y hx hy hc hG' hsF i
/-- 置换与非零缩放保持相对局部最大值的阶数。（原名 w216033） -/
theorem transferOrderExclusion {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (s : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (c x y : F) (i : Fin 4) (hπ : π 0 = i) (hc : c ≠ 0)
    (hs : ∀ j, s (π j) = c * octicPoint x y j)
    (h : ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    excludesOrderEight S (octicPoint x y) := by
  intro v w573381 heq
  have key : (Finset.univ.sup fun j => v.valuation F (s j)) =
      v.valuation F c * Finset.univ.sup fun j => v.valuation F (octicPoint x y j) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      have hj : s j = c * octicPoint x y (π.symm j) := by
        rw [← hs, Equiv.apply_symm_apply]
      rw [hj, map_mul]
      exact mul_le_mul_right
        (Finset.le_sup (f := fun j => v.valuation F (octicPoint x y j)) (Finset.mem_univ _)) _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j => v.valuation F (octicPoint x y j))
      rw [hj, ← map_mul, ← hs]
      exact Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ (π j))
  apply h v w573381
  rw [← hπ, hs 0, map_mul, heq, key, mul_left_comm]
/-- 参数关系使三次式的相反数成为平方，为零点阶数的偶性提供依据。（原名 w119191） -/
theorem negativeCubicIsSquare {F : Type} [Field F] [CharZero F] (x y : F) (hy : y ≠ 0)
    (hG : parameterRelation x y) :
    -x * (2 * x ^ 2 + 3 * x + 2) = ((x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y)) ^ 2 := by
  unfold parameterRelation at hG
  have w869344 : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, eq_div_iff (pow_ne_zero 2 w869344)]
  linear_combination (-((x + 1) ^ 2 * (y - 1) ^ 2 + 2 * x * y)) * hG
/-- 非零元素在有限素位的赋值可写为整数的乘法指数。（原名 w509790） -/
theorem valuationOfNonzero {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {z : F} (hz : z ≠ 0) : ∃ k : ℤ, v.valuation F z = WithZero.exp k :=
  ⟨WithZero.log (v.valuation F z), (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩
/-- 在二为单位的素位用平方恒等式证明参数零极点及二次因子零点的阶数为偶数。（原名 w372073） -/
theorem parityAwayFromTwo {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hG : parameterRelation x y) (h2 : v.valuation F 2 = 1) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0) :
    (v.valuation F x < 1 → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (-(2 * m : ℤ)) ∧
      v.valuation F (octicPoint x y 0) =
        WithZero.exp (-(8 * m : ℤ)) * Finset.univ.sup fun j => v.valuation F (octicPoint x y j)) ∧
    (1 < v.valuation F x → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (2 * m : ℤ)) ∧
    (v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1 → ∃ m : ℕ, 0 < m ∧
      v.valuation F (2 * x ^ 2 + 3 * x + 2) = WithZero.exp (-(2 * m : ℤ))) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have hV3 : v.valuation F 3 ≤ 1 := by
    have h3 : (3 : F) = 1 + 2 := by norm_num
    rw [h3]
    exact Valuation.map_add_le _ (by rw [map_one]) h2.le
  have hsq := negativeCubicIsSquare x y hy hG
  have hs0 : (x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y) ≠ 0 := by
    intro h
    have h0 : -x * (2 * x ^ 2 + 3 * x + 2) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hx) hg
    rw [hsq, h] at h0
    exact h0 (by ring)
  obtain ⟨w349351, hkx⟩ := valuationOfNonzero v hx
  obtain ⟨w835748, w105152⟩ := valuationOfNonzero v hg
  obtain ⟨w076561, w099518⟩ := valuationOfNonzero v hs0
  have hsum : w349351 + w835748 = 2 * w076561 := by
    have h := congrArg (v.valuation F) hsq
    rw [map_pow, Valuation.map_mul, Valuation.map_neg, hkx, w105152, w099518, ← WithZero.exp_add,
      ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    simpa [nsmul_eq_mul] using h
  have w480935 : v.valuation F (3 * x) ≤ WithZero.exp w349351 := by
    rw [Valuation.map_mul, hkx]
    exact mul_le_of_le_one_left' hV3
  have hx2 : v.valuation F (2 * x ^ 2) = WithZero.exp (2 * w349351) := by
    rw [Valuation.map_mul, map_pow, h2, one_mul, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hA : w349351 < 0 → w835748 = 0 := by
    intro hk
    have hlt : v.valuation F (2 * x ^ 2 + 3 * x) < v.valuation F 2 := by
      rw [h2]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [hx2, e0, WithZero.exp_lt_exp]; omega
      · exact lt_of_le_of_lt w480935 (by rw [e0, WithZero.exp_lt_exp]; exact hk)
    have w134342 := Valuation.map_add_eq_of_lt_right _ hlt
    rw [h2, w105152, e0, WithZero.exp_inj] at w134342
    exact w134342
  have hB : 0 < w349351 → w835748 = 2 * w349351 := by
    intro hk
    have hlt : v.valuation F (3 * x + 2) < v.valuation F (2 * x ^ 2) := by
      rw [hx2]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact lt_of_le_of_lt w480935 (by rw [WithZero.exp_lt_exp]; omega)
      · rw [h2, e0, WithZero.exp_lt_exp]; omega
    have w134342 := Valuation.map_add_eq_of_lt_left _ hlt
    rw [← add_assoc, w105152, hx2, WithZero.exp_inj] at w134342
    exact w134342
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have hk : w349351 < 0 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hA hk
    refine ⟨(-w076561).toNat, by omega, ?_, ?_⟩
    · rw [hkx, WithZero.exp_inj]; omega
    have hx1 : v.valuation F     (x + 1) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have w405861 := congrArg (v.valuation F) (show (x + 1) ^ 2 * (y + 1) ^ 2 = 2 * x * y from hG)
    rw [Valuation.map_mul, map_pow, map_pow, hx1, one_pow, one_mul, Valuation.map_mul,
      Valuation.map_mul, h2,     one_mul] at w405861
    obtain ⟨w983981, w026327⟩ := valuationOfNonzero v hy
    have hy1 : v.valuation F     y = 1 := by
      rcases lt_trichotomy w983981 0 with h | h | h
      · have hy' : v.valuation   F y < v.valuation F 1 := by
          rw [w026327, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ hy', map_one, one_pow, hkx, w026327,
          ← WithZero.exp_add,    e0, WithZero.exp_inj] at w405861
        omega
      · rw [w026327, h]; rfl
      · have hy' : v.valuation   F 1 < v.valuation F y := by
          rw [w026327, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ hy', hkx, w026327, ← WithZero.exp_add,
          ← WithZero.exp_nsmul,  WithZero.exp_inj, nsmul_eq_mul] at w405861
        push_cast at w405861
        omega
    have w961853 : v.valuation F (octicPoint x y 0) = WithZero.exp (4 * w349351) := by
      simp only [octicPoint, Matrix.cons_val_zero]
      rw [Valuation.map_mul,     Valuation.map_mul, map_pow, map_pow, h2, hy1, hkx, one_pow,
        one_mul, mul_one, ←      WithZero.exp_nsmul, nsmul_eq_mul]
      norm_num
    have hv1 : v.valuation F     (octicPoint x y 1) = 1 := by
      simp [octicPoint, h2, hy1]
    have w291978 : v.valuation F (octicPoint x y 2) = 1 := by
      simp [octicPoint, hy1, hx1]
    have w677075 : v.valuation F (octicPoint x y 3) = 1 := by
      simp [octicPoint, hx1]
    have hsup : (Finset.univ.sup fun j => v.valuation F (octicPoint x y j)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (hv1.symm.le.trans
        (Finset.le_sup (f :=     fun j => v.valuation F (octicPoint x y j)) (Finset.mem_univ 1)))
      fin_cases j
      · simp only [Fin.zero_eta, w961853, e0, WithZero.exp_le_exp]; omega
      · exact (show v.valuation  F (octicPoint x y 1) ≤ 1 from hv1.le)
      · exact (show v.valuation  F (octicPoint x y 2) ≤ 1 from w291978.le)
      · exact (show v.valuation  F (octicPoint x y 3) ≤ 1 from w677075.le)
    rw [hsup, mul_one, w961853,  WithZero.exp_inj]
    omega
  · have hk : 0 < w349351 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hB hk
    refine ⟨(w349351 / 2).toNat, by omega, ?_⟩
    rw [hkx, WithZero.exp_inj];  omega
  · have hk : w835748 < 0 := by rw [w105152, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hx0 : w349351 = 0 := by
      rcases lt_trichotomy w349351 0 with h | h | h
      · have := hA h; omega
      · exact h
      · have := hB h; omega
    refine ⟨(-w076561).toNat, by omega, ?_⟩
    rw [w105152, WithZero.exp_inj]; omega
/-- 一个至少为指定阶数的零点，给倒数的局部高度贡献相应倍数的对数范数。（原名 w037531） -/
theorem orderTimesLogNormLePosLog {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) (k : ℕ) (hx : x ≠ 0) (h : v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have w573381 : WithZero.exp (k : ℤ) ≤ v.valuation F x⁻¹ := by
    rw [map_inv₀]
    have h1 : WithZero.exp (k : ℤ) = (WithZero.exp (-(k : ℤ)))⁻¹ := by
      rw [WithZero.exp_neg, inv_inv]
    rw [h1]
    have w713276 : WithZero.exp (-(k : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact (inv_le_inv₀ (zero_lt_iff.mpr w713276) (zero_lt_iff.mpr h0)).mpr h
  have hN : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have w062960 : FinitePlace.mk v x⁻¹ =
      (WithZeroMulInt.toNNReal hN.ne_zero (v.valuation F x⁻¹) : ℝ) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone w573381
  have w354342 : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (k : ℤ)) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ k := by
    rw [WithZeroMulInt.toNNReal_neg_apply hN.ne_zero (x := WithZero.exp (k : ℤ))
      (by exact WithZero.coe_ne_zero)]
    exact zpow_natCast _ k
  rw [w354342] at hmono
  have hle : ((Ideal.absNorm v.asIdeal : ℝ)) ^ k ≤ FinitePlace.mk v x⁻¹ := by
    rw [w062960]; exact_mod_cast hmono
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hN
    linarith
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      = Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := by rw [Real.log_pow]
    _ ≤ Real.log (FinitePlace.mk v x⁻¹) := Real.log_le_log (pow_pos hpos k) hle
    _ ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
        rw [Real.posLog_apply]; exact le_max_right _ _
/-- 对这些局部估计求和，并用取倒数不改变高度的性质得到全局估计。（原名 w518561） -/
theorem weightedCountLeHeight {F : Type} [Field F] [NumberField F] (x : F) (k : ℕ)
    (P : HeightOneSpectrum (𝓞 F) → Prop) (hx : x ≠ 0)
    (hP : ∀ v, P v → v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * v655071 P ≤ logHeight₁ x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ x
  set g : FinitePlace F → ℝ := fun w => Real.posLog (w x⁻¹) with w697879
  set f : FinitePlace F → ℝ := fun w =>
    if P w.maximalIdeal then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with w059655
  have hfg : ∀ w, (k : ℝ) * f w ≤ g w := by
    intro w
    simp only [w059655, w697879]
    split_ifs with hp
    · have := orderTimesLogNormLePosLog w.maximalIdeal x k hx (hP _ hp)
      rwa [FinitePlace.mk_maximalIdeal] at this
    · simp [Real.posLog_nonneg]
  have w617967 : ∀ w, f w ≠ 0 → 0 < f w := by
    intro w hw
    simp only [w059655] at hw ⊢
    split_ifs at hw ⊢ with hp
    · apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    · exact absurd rfl hw
  have hgs : (Function.support g).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    simp only [w697879]
    rw [h1, Real.posLog_one]
  have w596599 : (Function.support fun w => (k : ℝ) * f w).Finite := by
    refine hgs.subset ?_
    intro w hw
    simp only [Function.mem_support] at hw ⊢
    have h1 : 0 < f w := w617967 w (right_ne_zero_of_mul hw)
    have h2 := hfg w
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h3 : 0 < (k : ℝ) * f w := mul_pos hk' h1
    intro h0
    linarith
  have w725415 : v655071 P = ∑ᶠ w, f w := by
    unfold v655071
    simp_rw [finsum_eq_if]
    exact (finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))).symm
  have w075085 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  calc (k : ℝ) * v655071 P = ∑ᶠ w, (k : ℝ) * f w := by rw [w725415, mul_finsum]
    _ ≤ ∑ᶠ w, g w := finsum_le_finsum w596599 hgs hfg
    _ ≤ logHeight₁ x⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        linarith
    _ = logHeight₁ x := logHeight₁_inv x
/-- 二次式在参数处的高度至多为两倍参数高度加一个与参数无关的常数。（原名 w734413） -/
theorem quadraticHeightWithConstant (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ x : F, logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + C := by
  refine ⟨2 * ((totalWeight F : ℝ) * Real.log 2) + 2 * logHeight₁ (2 : F) + logHeight₁ (3 : F),
    fun x => ?_⟩
  have e : (2 : F) * x ^ 2 + 3 * x + 2 = x * (2 * x + 3) + 2 := by ring
  rw [e]
  have h1 := logHeight₁_add_le (x * (2 * x + 3)) (2 : F)
  have h2 := logHeight₁_mul_le x (2 * x + 3)
  have h3 := logHeight₁_add_le (2 * x) (3 : F)
  have h4 := logHeight₁_mul_le (2 : F) x
  linarith
/-- 在有限支集上按包含关系比较素位的对数权重和。（原名 w011796） -/
theorem weightedCountMonotone {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    v655071 P ≤ v655071 Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v w573381 => h v w573381
  have hd : Disjoint {v | P v} ({v | Q v} \ {v | P v}) := Set.disjoint_sdiff_right
  have hu : {v | P v} ∪ ({v | Q v} \ {v | P v}) = {v | Q v} :=
    Set.union_sdiff_cancel fun v w573381 => h v w573381
  have e := finsum_mem_union
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hd hP
    (hQ.subset Set.sdiff_subset)
  rw [hu] at e
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | Q v} \ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith
/-- 两个有限素位集的并的权重不超过两者权重之和。（原名 w204121） -/
theorem weightedCountUnion {F : Type} [Field F] [NumberField F] (P Q : HeightOneSpectrum (𝓞 F) → Prop)
    (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    v655071 (fun v => P v ∨ Q v) ≤ v655071 P + v655071 Q := by
  have e := finsum_mem_union_inter
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v} ∪ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith
/-- 非零元素只有有限多个赋值异于一的有限素位。（原名 w471023） -/
theorem finiteNonunitPlaces {F : Type} [Field F] [NumberField F] (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v w573381
  have h0 : 0 < v.valuation F x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rcases lt_or_gt_of_ne w573381 with h | h
  · right
    show 1 < v.valuation F x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ h0).2 h
  · exact Or.inl h
/-- 分别计数参数的零点、极点与二次因子的零点，得到斜率为 7/4的估计。（原名 w000815） -/
theorem cubicRadicalUpperWithConstant (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) :
    ∃ C : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → parameterRelation x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 → excludesOrderEight S (octicPoint x y) →
      v655071 (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + C := by
  obtain ⟨C1, w821773⟩ := quadraticHeightWithConstant F
  obtain ⟨A, hA⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1) := ⟨_, fun v => Iff.rfl⟩
  have w004698 : {v | A v}.Finite :=
    (hS.union (finiteNonunitPlaces (2 : F) two_ne_zero)).subset fun v w573381 => (hA v).1 w573381
  refine ⟨v655071 A + C1 / 2, ?_⟩
  intro x y hx hy hG hg w376869
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v w573381 => by
    rw [hA, not_or, not_not] at w573381; exact w573381
  obtain ⟨Z, w512847⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨w985113, w137131⟩ : ∃ w985113 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, w985113 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have w051239 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w512847 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm, w340610⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at w340610
      exact w376869 v w651042 w340610
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (hPl v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have w075897 : ∀ v, w985113 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w137131 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hgm⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have w230147 := weightedCountLeHeight x 4 Z hx w051239
  have w860387 := weightedCountLeHeight x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have w344235 := weightedCountLeHeight _ 2 w985113 hg w075897
  rw [logHeight₁_inv] at w860387
  have hI := w821773 x
  have hxf := finiteNonunitPlaces x hx
  have w179284 : {v | Z v}.Finite := hxf.subset fun v w573381 => ne_of_lt ((w512847 v).1 w573381).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v w573381 => ne_of_gt ((hPl v).1 w573381).2
  have hGf : {v | w985113 v}.Finite :=
    (finiteNonunitPlaces _ hg).subset fun v w573381 => ne_of_lt ((w137131 v).1 w573381).2
  have w798805 : {v | Pl v ∨ w985113 v}.Finite := (hPf.union hGf).subset fun v w573381 => w573381
  have w832939 : {v | Z v ∨ (Pl v ∨ w985113 v)}.Finite := (w179284.union w798805).subset fun v w573381 => w573381
  have w830737 : {v | A v ∨ (Z v ∨ (Pl v ∨ w985113 v))}.Finite := (w004698.union w832939).subset fun v w573381 => w573381
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ w985113 v)) := by
    intro v w573381
    by_cases w057364 : A v
    · exact Or.inl w057364
    right
    rcases w573381 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨w057364, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((w512847 v).2 ⟨w057364, hx1⟩)
      · refine Or.inr (Or.inr ((w137131 v).2 ⟨w057364, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := weightedCountMonotone _ _ w830737 hcov
  have h2 := weightedCountUnion A _ w004698 w832939
  have h3 := weightedCountUnion Z _ w179284 w798805
  have h4 := weightedCountUnion Pl w985113 hPf hGf
  push_cast at w230147 w860387 w344235
  linarith
/-- 由参数曲线导出的整系数三次式，根基估计将应用于它的取值。（原名 w379523） -/
def radicalCubic : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
    + Polynomial.C 2 * Polynomial.X + Polynomial.C 0
/-- 将整系数三次式映到有理系数多项式环。（原名 w187350） -/
theorem mapRadicalCubic : radicalCubic.map (Int.castRingHom ℚ) =
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
      + Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
  simp [radicalCubic, Polynomial.C_ofNat]
/-- 由首项非零得该多项式次数为三。（原名 w335489） -/
theorem degreeRadicalCubic : (radicalCubic.map (Int.castRingHom ℚ)).natDegree = 3 := by
  rw [mapRadicalCubic]
  exact Polynomial.natDegree_cubic (by norm_num)
/-- 验证三次式与导数互素，从而可分。（原名 w012630） -/
theorem separableRadicalCubic : (radicalCubic.map (Int.castRingHom ℚ)).Separable := by
  rw [mapRadicalCubic]
  refine ⟨Polynomial.C (-9 / 7) * Polynomial.X + Polynomial.C (-18 / 7),
    Polynomial.C (3 / 7) * Polynomial.X ^ 2 + Polynomial.C (15 / 14) * Polynomial.X
      + Polynomial.C (1 / 2), ?_⟩
  apply Polynomial.funext
  intro r
  simp
  ring
/-- 逐项验证三次式的系数绝对值至多为三。（原名 w475141） -/
theorem coefficientsRadicalCubic : ∀ i, |radicalCubic.coeff i| ≤ ((3 : ℕ) : ℤ) := by
  intro i
  simp only [radicalCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> (try omega) <;> norm_num
/-- 在特征零域中求值得到参数与二次因子的乘积。（原名 w218187） -/
theorem evalRadicalCubic {F : Type} [Field F] [CharZero F] (x : F) :
    Polynomial.aeval x (radicalCubic.map (Int.castRingHom ℚ)) = x * (2 * x ^ 2 + 3 * x + 2) := by
  rw [mapRadicalCubic]
  simp
  ring
/-- 比较三次式的根基上界和下界，利用斜率之差控制第一个参数的高度。（原名 w117592） -/
theorem boundedParameterHeight (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : w295008 A) (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    ∃ B : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → parameterRelation x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 →
      excludesOrderEight S (octicPoint x y) → logHeight₁ x ≤ B := by
  obtain ⟨C, hC⟩ := cubicRadicalUpperWithConstant F S hS
  have w372449 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨36 / 5 * (C + (finrank ℚ F : ℝ) *
    ((A radicalCubic.natDegree 3 (finrank ℚ F) 8 : ℝ) * (1 + Real.log |(discr F : ℝ)|))),
    fun x y hx hy hG hg hO => ?_⟩
  have h1 := hC x y hx hy hG hg hO
  have w713276 : Polynomial.aeval x (radicalCubic.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [evalRadicalCubic]
    exact mul_ne_zero hx hg
  have h2 := hA radicalCubic separableRadicalCubic 3 (finrank ℚ F) 8 coefficientsRadicalCubic F rfl x w713276
  rw [degreeRadicalCubic, evalRadicalCubic] at h2
  unfold ht at h2
  have key := mul_le_mul_of_nonneg_right h2 w372449.le
  rw [mul_assoc, div_mul_cancel₀ _ w372449.ne', add_mul, div_mul_cancel₀ _ w372449.ne'] at key
  have hc : ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 := by norm_num
  rw [hc] at key
  linarith
/-- 固定第一个参数，曲线方程给出有限多个第二参数。（原名 w137178） -/
theorem finiteSecondParameter {K : Type} [Field K] [CharZero K] (x : K) :
    {y : K | parameterRelation x y}.Finite := by
  let q : Polynomial K := Polynomial.C ((x + 1) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (x + 1) ^ 2 - 2 * x) * Polynomial.X + Polynomial.C ((x + 1) ^ 2)
  have w000881 : ∀ y, q.eval y = (x + 1) ^ 2 * (y + 1) ^ 2 - 2 * x * y := by
    intro y
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hq : q ≠ 0 := by
    intro h0
    have e0 := w000881 0
    have e1 := w000881 1
    rw [h0, Polynomial.eval_zero] at e0 e1
    have hx2 : (x + 1) ^ 2 = 0 := by linear_combination -e0
    have hx1 : x + 1 = 0 := by simpa using hx2
    have hx : x = -1 := by linear_combination hx1
    subst hx
    norm_num at e1
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, parameterRelation] at hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, w000881]
  linear_combination hy
/-- 二次因子为零的参数只有有限多个。（原名 w204752） -/
theorem finiteQuadraticExceptions {K : Type} [Field K] [CharZero K] :
    {x : K | 2 * x ^ 2 + 3 * x + 2 = 0}.Finite := by
  let q : Polynomial K := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X
    + Polynomial.C 2
  have w000881 : ∀ x, q.eval x = 2 * x ^ 2 + 3 * x + 2 := by
    intro x
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hq : q ≠ 0 := by
    intro h0
    have e0 := w000881 0
    rw [h0, Polynomial.eval_zero] at e0
    norm_num at e0
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, w000881]
  exact hx
/-- 合并有界高度给出的有限集与二次因子的根集，再逐个考虑第二参数。（原名 w798077） -/
theorem finiteAdmissiblePairs (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : w295008 A) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ parameterRelation p.1 p.2 ∧ excludesOrderEight S (octicPoint p.1 p.2)}.Finite := by
  obtain ⟨B, hB⟩ := boundedParameterHeight A hA F S hS
  have hX : {x : F | logHeight₁ x ≤ B ∨ 2 * x ^ 2 + 3 * x + 2 = 0}.Finite :=
    ((NumberField.finite_setOfPred_logHeight₁_le F B).union finiteQuadraticExceptions).subset
      fun x hx => hx
  refine (hX.biUnion fun x _ => (Set.finite_singleton x).prod (finiteSecondParameter x)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hO⟩
  refine Set.mem_biUnion (x := x) ?_ (Set.mk_mem_prod rfl hG)
  by_cases hg : 2 * x ^ 2 + 3 * x + 2 = 0
  · exact Or.inr hg
  · exact Or.inl (hB x y hx hy hG hg hO)
/-- 扩域上给定有限多个参数对，首坐标为一的条件决定比例因子。（原名 w459660） -/
theorem finiteNormalizedPointsOverExtension {F K : Type} [Field F] [Field K] (ι : F →+* K) (T : Set (K × K))
    (hT : T.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧
      ∀ j, ι (s (σ j)) = lam * octicPoint X Y j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ T).Finite := Set.finite_univ.prod hT
  refine Set.Finite.of_finite_image (f := fun (s : Fin 4 → F) (k : Fin 4) => ι (s k))
    ((hfin.image (fun q : Equiv.Perm (Fin 4) × (K × K) => fun k =>
      (octicPoint q.2.1 q.2.2 (q.1.symm 0))⁻¹ * octicPoint q.2.1 q.2.2 (q.1.symm k))).subset ?_) ?_
  · rintro _ ⟨s, ⟨h0, σ, X, Y, lam, hXY, hs⟩, rfl⟩
    refine ⟨(σ, (X, Y)), ⟨Set.mem_univ _, hXY⟩, ?_⟩
    have w918091 := hs (σ.symm 0)
    rw [Equiv.apply_symm_apply, h0, map_one] at w918091
    have hl : lam = (octicPoint X Y (σ.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left w918091.symm
    funext k
    have hk := hs (σ.symm k)
    rw [Equiv.apply_symm_apply] at hk
    simp only [hk, hl]
  · intro a _ b _ hab
    funext k
    exact ι.injective (congrFun hab k)
/-- 基域上的有限个参数对只给出有限个首坐标为一的四元组。（原名 w470822） -/
theorem finiteNormalizedPointsOverBase {F : Type} [Field F] (G : Set (F × F)) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧
      ∀ j, s (π j) = c * octicPoint p.1 p.2 j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ G).Finite := Set.finite_univ.prod hG
  refine (hfin.image (fun q : Equiv.Perm (Fin 4) × (F × F) => fun k =>
      (octicPoint q.2.1 q.2.2 (q.1.symm 0))⁻¹ * octicPoint q.2.1 q.2.2 (q.1.symm k))).subset ?_
  rintro s ⟨h0, π, c, p, hp, hs⟩
  refine ⟨(π, p), ⟨Set.mem_univ _, hp⟩, ?_⟩
  have w918091 := hs (π.symm 0)
  rw [Equiv.apply_symm_apply, h0] at w918091
  have hc : c = (octicPoint p.1 p.2 (π.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left w918091.symm
  funext k
  have hk := hs (π.symm k)
  rw [Equiv.apply_symm_apply] at hk
  simp only [hk, hc]
/-- 取扩域上的例外点和基域上可下降点的并即可保持有限性。（原名 w284496） -/
theorem finiteUnionOfNormalizedPoints {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (T : Set (K × K))
    (G : Set (F × F)) (hT : T.Finite) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ (∀ j, s j ≠ 0) ∧
      ((∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧ ∀ j, ι (s (σ j)) = lam * octicPoint X Y j) ∨
        ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧ ∀ j, s (π j) = c * octicPoint p.1 p.2 j)}.Finite := by
  refine ((finiteNormalizedPointsOverExtension ι T hT).union (finiteNormalizedPointsOverBase G hG)).subset ?_
  rintro s ⟨h0, -, h | h⟩
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h0, h⟩
end OcticParameters
/-- 对满足局部排除条件的八次幂解作参数下降，分出有限例外集。（原名 w881496） -/
theorem finiteNormalizedOcticSolutions : w311907 := by
  intro A hA F _ _ S i hS
  refine (OcticParameters.finiteUnionOfNormalizedPoints (algebraMap F (AlgebraicClosure F)) _ _
    (OcticParameters.finiteExceptionalParameterPairs (AlgebraicClosure F))
    (OcticParameters.finiteAdmissiblePairs A hA F S hS)).subset ?_
  rintro s ⟨h0, hP, hY, hloc⟩
  have w713276 : ∀ j, algebraMap F (AlgebraicClosure F) (s j) ≠ 0 := fun j =>
    (map_ne_zero _).2 (hP.2.1 j)
  obtain ⟨σ, X, Y, lam, hX, w597482, hl, hG, hs⟩ := OcticParameters.parametrizeOctic _ _ w713276 hY
  refine ⟨h0, hP.2.1, ?_⟩
  have hF : ∀ j, lam * OcticParameters.octicPoint X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)) :=
    fun j => ⟨s (σ j), hs j⟩
  rcases OcticParameters.descendAuxiliaryParameter _ X Y lam hX w597482 hl hG hF with hW | hL
  · obtain ⟨hx, hy⟩ := OcticParameters.descendBothParameters _ X Y lam hX w597482 hl hG hF hW
    by_cases hE : X ^ 8 = 1 ∨ Y ^ 8 = 1
    · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, w597482, hG, Or.inr hE⟩, hs⟩
    · rw [not_or] at hE
      obtain ⟨x, rfl⟩ := hx.resolve_right hE.1
      obtain ⟨y, rfl⟩ := hy.resolve_right hE.2
      obtain ⟨π, c, x', y', hπ, hc, hx', hy', hg, hs'⟩ := OcticParameters.descendWithChosenIndex _ s σ x y lam
        (by rintro rfl; exact hX (map_zero _)) (by rintro rfl; exact w597482 (map_zero _)) hl hG hs i
      exact Or.inr ⟨π, c, (x', y'),
        ⟨hx', hy', hg, OcticParameters.transferOrderExclusion S s π c x' y' i hπ hc hs' hloc⟩, hs'⟩
  · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, w597482, hG, Or.inl hL⟩, hs⟩
end Arithmetic.LevelSeven.Field
end
end

/-! ## 分裂一个非零项，估计二进素位的额外贡献 -/

/- P.M08018 · PlaneOcticHeights.InlInrMulNeZero -/
section
noncomputable section
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers
namespace splitVanishingTerm
/-- 估计分裂系数所引入的向量的高度，只有无穷素位产生正贡献。（原名 w221717） -/
theorem dyadicHeight (F : Type) [Field F] [NumberField F] :
    logHeight ![(1 : F), -2, 2, 2] ≤ finrank ℚ F * Real.log 2 := by
  have h1 : ![(1 : F), -2, 2, 2] = (![-1, 1] ∘ ![1, 0, 1, 1]) * (![2, 1] ∘ ![1, 0, 0, 0]) := by
    ext j; fin_cases j <;> simp
  have h2 : logHeight ![(-1 : F), 1] = 0 := by
    rw [← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]
  have h3 : logHeight ![(2 : F), 1] ≤ finrank ℚ F * Real.log 2 := by
    rw [← logHeight₁_eq_logHeight]
    have := logHeight₁_sum_le (K := F) (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    simp [totalWeight_eq_finrank] at this
    exact this
  rw [h1]
  refine (logHeight_mul_le _ _).trans ?_
  have := logHeight_comp_le ![(1 : Fin 2), 0, 1, 1] ![(-1 : F), 1]
  have := logHeight_comp_le ![(1 : Fin 2), 0, 0, 0] ![(2 : F), 1]
  linarith
/-- 将分类参数从二十八增加到二十九，吸收系数与二进素位两项代价。（原名 w730496） -/
theorem absorbDyadicCost (d : ℕ) : d + ack 13 28 * d + ack 13 (d + 28) ≤ ack 13 (d + 29) := by
  have e : ack 13 (d + 29) = ack 12 (ack 13 (d + 28)) := ack_succ_succ 12 (d + 28)
  set A := ack 13 (d + 28)
  have h1 : (ack 9 A + 1) ^ 2 ≤ ack 12 A := ack_add_one_sq_lt_ack_add_three 9 A
  have h2 : A < ack 9 A := lt_ack_right 9 A
  have h3 : ack 13 28 ≤ A := ack_mono_right 13 (by omega)
  have h4 : d + 28 < A := lt_ack_right 13 (d + 28)
  rw [e]
  nlinarith
/-- 当待计数的集合包含于两个有限集的并时，按素位分别比较权重。（原名 w038978） -/
theorem weightUnionLe {F : Type} [Field F] [NumberField F] {P Q R : HeightOneSpectrum (𝓞 F) → Prop}
    (hQ : {v | Q v}.Finite) (hR : {v | R v}.Finite) (h : ∀ v, P v → Q v ∨ R v) :
    v655071 P ≤ v655071 Q + v655071 R := by
  classical
  have hP : {v | P v}.Finite := (hQ.union hR).subset fun v w573381 => h v w573381
  have e : ∀ (S : HeightOneSpectrum (𝓞 F) → Prop) (hS : {v | S v}.Finite),
      v655071 S = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal) := fun S hS =>
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hS
  rw [e P hP, e Q hQ, e R hR]
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    fun v => Real.log_natCast_nonneg _
  calc ∑ v ∈ hP.toFinset, Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hQ.toFinset ∪ hR.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v
        intro v w573381
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at w573381 ⊢
        exact h v w573381
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        have := Finset.sum_nonneg fun v (_ : v ∈ hQ.toFinset ∩ hR.toFinset) => hnn v
        linarith
/-- 非零系数的非单位素位集有限。（原名 w694172） -/
theorem finiteCoefficientSupport {F : Type} [Field F] [NumberField F] {k : F} (hk : k ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F k ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) k).union
    (HeightOneSpectrum.Support.finite (𝓞 F) k⁻¹)).subset fun v w573381 => ?_
  simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_union] at w573381 ⊢
  rcases lt_or_gt_of_ne w573381 with h | h
  · right
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hk, h⟩
  · left; exact h
/-- 二以上各素理想的对数范数之和不超过域次数乘以二的自然对数。（原名 w647961） -/
theorem aboveTwoWeight {F : Type} [Field F] [NumberField F] :
    v655071 (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) ≤ finrank ℚ F * Real.log 2 := by
  classical
  have hT := finiteCoefficientSupport (F := F) (k := 2) two_ne_zero
  rw [show v655071 (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) = _ from
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hT]
  set T := hT.toFinset
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot))
  rw [← Real.log_prod (fun v _ => hpos v)]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(2 : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v _ w _ hvw
      exact Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.coprime_of_ne w.isMaximal
        fun h => hvw (HeightOneSpectrum.ext h))
    · intro v w573381
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at w573381
      apply (HeightOneSpectrum.valuation_lt_one_iff_dvd (K := F) v (2 : 𝓞 F)).mp
      have h2 : v.valuation F ((2 : 𝓞 F) : F) = v.valuation F 2 := by
        congr 1
      have h1 := HeightOneSpectrum.valuation_le_one (K := F) v (2 : 𝓞 F)
      rw [h2] at h1 ⊢
      exact lt_of_le_of_ne h1 w573381
  have hd := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_singleton, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank] at hd
  have hn := Nat.le_of_dvd (by simp) hd
  have hn' : ((∏ v ∈ T, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ (2 : ℝ) ^ finrank ℚ F := by
    exact_mod_cast (by simpa using hn)
  rw [← Real.log_pow]
  push_cast at hn'
  exact Real.log_le_log
    (Finset.prod_pos fun v _ => lt_of_le_of_ne (by positivity) (hpos v).symm) hn'
/-- 重复坐标的映射若覆盖所有非零坐标，则新向量的射影高度至少与原向量一样大。（原名 w157214） -/
theorem heightOfCoveredSupport {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (f : Fin 4 → Fin 4)
    (h : ∀ j, x j ≠ 0 → ∃ k, f k = j) : logHeight x ≤ logHeight (x ∘ f) := by
  rw [logHeight_eq_logHeight_restrict_support]
  have e : (fun i : x.support => x i.val) =
      (x ∘ f) ∘ fun i : x.support => (h i.val (Function.mem_support.mp i.prop)).choose := by
    funext i
    simp [(h i.val (Function.mem_support.mp i.prop)).choose_spec]
  rw [e]
  exact logHeight_comp_le _ _
/-- 把与其余两项均不相等的一项写作其两倍减去自身，逐对排除相消。（原名 w814917） -/
theorem splitSum {F : Type} [Field F] [CharZero F] (ta tb w654577 : F) (w630299 : ta ≠ 0) (w802162 : tb ≠ 0)
    (hte : w654577 ≠ 0) (hs : ta + tb + w654577 = 0) (hab : ta ≠ tb) (hae : ta ≠ w654577) :
    IsNondegenerateZeroSum ![2 * ta, -ta, tb, w654577] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]; linear_combination hs
  · intro j; fin_cases j <;> simp [w630299, w802162, hte]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (exact fun h => w630299 (by linear_combination h))
    | (exact fun h => hae (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination -h))
    | (exact fun h => hae (by linear_combination -h))
    | (exact fun h => w630299 (by linear_combination hs - h))
/-- 给新系数的倒数向量统一乘二，再用射影高度的乘法不等式。（原名 w369367） -/
theorem splitCoefficientCost {F : Type} [Field F] [NumberField F] (c : Fin 4 → F)
    (a b e : Fin 4) :
    logHeight (![2 * c a, -c a, c b, c e])⁻¹ ≤ logHeight c⁻¹ + finrank ℚ F * Real.log 2 := by
  have h : (2 : F) • (![2 * c a, -c a, c b, c e])⁻¹ =
      ![(1 : F), -2, 2, 2] * (c⁻¹ ∘ ![a, a, b, e]) := by
    ext j; fin_cases j <;> simp; field_simp
  rw [← logHeight_smul_eq_logHeight _ (two_ne_zero : (2 : F) ≠ 0), h]
  have := logHeight_mul_le ![(1 : F), -2, 2, 2] (c⁻¹ ∘ ![a, a, b, e])
  have := logHeight_comp_le ![a, a, b, e] c⁻¹
  have := dyadicHeight F
  linarith
/-- 对分裂后的四个非零项应用高度界，合并系数、二进素位和判别式的代价。（原名 v537254） -/
theorem heightOfSplit (hD : NonzeroBound) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (w393059 : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (a b e : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = a ∨ j = b ∨ j = e) (ha : c a * x a ^ N ≠ 0)
    (hb : c b * x b ^ N ≠ 0) (he : c e * x e ^ N ≠ 0)
    (hs : c a * x a ^ N + c b * x b ^ N + c e * x e ^ N = 0)
    (hab : c a * x a ^ N ≠ c b * x b ^ N) (hae : c a * x a ^ N ≠ c e * x e ^ N) :
    HeightLe 29 N c x := by
  -- 复制第 a 个坐标时把系数改成两倍与相反数，从而保持总和。
  set f : Fin 4 → Fin 4 := ![a, a, b, e] with hf
  set c' : Fin 4 → F := ![2 * c a, -c a, c b, c e] with hc'
  have hP : IsNondegenerateZeroSum fun j => c' j * (x ∘ f) j ^ N := by
    have : (fun j => c' j * (x ∘ f) j ^ N) =
        ![2 * (c a * x a ^ N), -(c a * x a ^ N), c b * x b ^ N, c e * x e ^ N] := by
      ext j; fin_cases j <;> (simp [c', f]; try ring)
    rw [this]
    exact splitSum _ _ _ ha hb he hs hab hae
  have hH := hD F N hN w393059 c' (x ∘ f) hP
  unfold HeightLe at hH ⊢
  have h1 : logHeight x ≤ logHeight (x ∘ f) := by
    refine heightOfCoveredSupport x f fun j hj => ?_
    rcases hcov j hj with h | h | h
    · exact ⟨0, by simp [f, h]⟩
    · exact ⟨2, by simp [f, h]⟩
    · exact ⟨3, by simp [f, h]⟩
  have h2 := splitCoefficientCost c a b e
  have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite := by
    rw [Set.ofPred_exists]
    exact Set.finite_iUnion fun i => finiteCoefficientSupport (hc i)
  -- 若原系数和二都是单位，则所有新系数也都是单位。
  have h3 : (v655071 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c' i) ≠ 1) ≤
      (v655071 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        v655071 fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1 := by
    refine weightUnionLe hfin (finiteCoefficientSupport two_ne_zero) fun v w573381 => ?_
    obtain ⟨i, hi⟩ := w573381
    by_contra hcon
    push Not at hcon
    apply hi
    fin_cases i <;> simp [c', hcon.1, hcon.2]
  have h4 := aboveTwoWeight (F := F)
  have h5 : ((finrank ℚ F : ℕ) : ℝ) + (ack 13 28 : ℕ) * (finrank ℚ F : ℕ) +
      (ack 13 (finrank ℚ F + 28) : ℕ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
    exact_mod_cast absorbDyadicCost (finrank ℚ F)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ (ack 13 28 : ℕ) := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hx : (N : ℝ) * logHeight x ≤ N * logHeight (x ∘ f) := mul_le_mul_of_nonneg_left h1 w595136
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := by nlinarith
  have w053404 : ((ack 13 28 : ℕ) : ℝ) * (v655071 fun v : HeightOneSpectrum (𝓞 F) => ∃ i,
      v.valuation F (c' i) ≠ 1) ≤ (ack 13 28 : ℕ) * ((v655071 fun v : HeightOneSpectrum (𝓞 F) =>
        ∃ i, v.valuation F (c i) ≠ 1) + finrank ℚ F) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have w328243 : ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) * 1 ≤
      ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) *
        (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_left hdisc ?_
    nlinarith
  nlinarith
/-- 在三个非零且和为零的项中选出与另两项都不相等的一项进行分裂。（原名 v918387） -/
theorem chooseSplit (hD : NonzeroBound) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (w393059 : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (p q r : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = p ∨ j = q ∨ j = r) (hp : c p * x p ^ N ≠ 0)
    (hq : c q * x q ^ N ≠ 0) (hr : c r * x r ^ N ≠ 0)
    (hs : c p * x p ^ N + c q * x q ^ N + c r * x r ^ N = 0) : HeightLe 29 N c x := by
  by_cases hpq : c p * x p ^ N = c q * x q ^ N
  · refine heightOfSplit hD hN w393059 hc r p q (fun j hj => ?_) hr hp hq (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpq - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpq - h) / 3
  by_cases hpr : c p * x p ^ N = c r * x r ^ N
  · refine heightOfSplit hD hN w393059 hc q p r (fun j hj => ?_) hq hp hr (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpr - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpr - h) / 3
  exact heightOfSplit hD hN w393059 hc p q r hcov hp hq hr hs hpq hpr
end splitVanishingTerm
/-- 若有零坐标，则其余三项均非零。按零坐标的位置排列这三项后应用分裂估计。（原名 w502001） -/
theorem splitVanishingTerm : RemoveZeroCoordinates := by
  intro hD F _ _ N hN w393059 c x hc hsum w286148
  have w595136 : N ≠ 0 := by omega
  by_cases h0 : ∀ i, x i ≠ 0
  · have hH := hD F N hN w393059 c x
      ⟨hsum, fun i => mul_ne_zero (hc i) (pow_ne_zero _ (h0 i)), w286148⟩
    unfold HeightLe at hH ⊢
    have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have hA : ((ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
      exact_mod_cast ack_mono_right 13 (by omega)
    nlinarith
  -- 不能同时有两个零坐标，否则这两项的和为零。
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have ht : ∀ j, j ≠ i → c j * x j ^ N ≠ 0 := by
    intro j hj h
    apply w286148 j i hj
    rw [h, hi, zero_pow w595136, mul_zero, add_zero]
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi
  · refine splitVanishingTerm.chooseSplit hD hN w393059 hc 1 2 3 (fun j hj => ?_) (ht 1 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow w595136] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine splitVanishingTerm.chooseSplit hD hN w393059 hc 0 2 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow w595136] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine splitVanishingTerm.chooseSplit hD hN w393059 hc 0 1 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow w595136] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine splitVanishingTerm.chooseSplit hD hN w393059 hc 0 1 2 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 2 (by decide))
      (by rw [hi, zero_pow w595136] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
end Arithmetic.PlaneOctic
end
end

/-! ## 组装二择结论，统一控制增长函数 -/

/- P.M84640 · PlaneOcticHeights.MixedExponentBounds -/
section
namespace Arithmetic.FourTermBounds
open Arithmetic.V.w618655 Corollaries Arithmetic.LevelSeven Arithmetic.LevelSeven.Field w832602.CSys NumberField IsDedekindDomain Height Module
/-- 展开两个八次幂之和，将参数关系代入，得到四项的和为零。（原名 w545194） -/
theorem sumZeroOfOcticBox {R : Type} [Field R] {u : Fin 4 → R} (h : TwoAdicEighthPowers.BoxCondition_2 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a
/-- 消元与合成域估计中用到的两次迭代增长函数。（原名 w486558） -/
def degreeGrowth : ℕ → ℕ := jump^[2] fun b => (b + 2) ^ (b + 2)
/-- 以 Ackermann 函数的第十二层控制上述增长函数。（原名 w234420） -/
theorem degreeGrowthLeAck (b : ℕ) : degreeGrowth b ≤ ack 12 b :=
  (w069405 DegreeBounds.w793718 2 b).trans ((DegreeBounds.w080053 6 5 b).trans (DegreeBounds.w336451 7 b 5))
/-- 将同一增长函数迭代两次，分别得到消元所需的次数界和合成域判别式界。（原名 w858886） -/
theorem degreeAndCompositumEstimates {G : ℕ → ℕ} (h : ValH G) :
    DegreeBounds.w830581 (jump^[2] G) ∧ w342707 fun m => jump^[2] G m * (2 * m + 3) :=
  have w271445 : v383889 1 G (jump^[1] G) := ⟨h, fun _ => le_rfl⟩
  have w630743 : v383889 1 (jump^[1] G) (jump^[2] G) := ⟨h.w812168 1, fun _ => le_rfl⟩
  ⟨w530595.w774331 _ _ w630743 (Curves.w493202 _ _ w271445.lift) (w530595.w030589 _ _ w271445.lift),
    compositumDiscriminantEstimate (h.w812168 2).1 (Curves.w493202 _ _ w630743.lift)⟩
/-- 组合有效 Vojta 不等式、可分多项式的根基估计与低亏格函数域分类，得到八次幂表示或高度界。（原名 w703992） -/
theorem heightDichotomy : v534810 w945811 (w300917 w945811) degreeGrowth (fun m => degreeGrowth m * (2 * m + 3))
    (w949699 w365714 w602439 E.A0A) :=
  have j := degreeAndCompositumEstimates (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  w739288 _ _ _ _ _ (transferVojtaEstimate (w780095 constantZeroAux).2.2.1) (transferPolynomialRadical (w110834 abcStatementRelativeInequalityAt_4)) j.1 j.2 normalizedHeightPreserved
    w754596 w771658 w321270 w846737 (w480564 polynomialBound genusBound functionFieldBound) w107560
    w262877 w384804 w172067 w780122 w390814 w438935
/-- 将三个仿射坐标对应的增长函数化到固定参数八。（原名 w124849） -/
theorem growthAtThree : w945811 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)
/-- 代入迭代增长估计，得到只含 Ackermann 函数的二择结论。（原名 w964264） -/
theorem explicitHeightDichotomy : w534423 :=
  w002182 degreeGrowthLeAck (fun d n => (E.towerBoundAux_4 d n).trans (w956406 9 _)) growthAtThree
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) heightDichotomy
/-- 对当前四元组应用二择结论，第二种情形的首项由低阶素位的权重控制。（原名 w230105） -/
theorem octicOrHeightBound (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : IsNondegenerateZeroSum s) :
    (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * smallOrderWeight s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  explicitHeightDichotomy F s h
end Arithmetic.FourTermBounds
end

/-! ## 有效高度估计及局部阶数排除 -/

/- P.M02276 · PlaneOcticHeights.LogHeightBound -/
section
noncomputable section
namespace Arithmetic.FourTermBounds
open NumberField IsDedekindDomain Height Module WithZero IntermediateField Arithmetic.LevelSeven Arithmetic.LevelSeven.Field TwoAdicEighthPowers
open Arithmetic.LevelSeven.Field.OcticParameters
section
variable {M : Type} [Field M] [NumberField M] {x y : M}
/-- 对数高度的加法不等式中用域次数控制无穷素位的误差。（原名 v473267） -/
theorem affineHeightAdd (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]
/-- 用加一归纳得到自然数的高度上界。（原名 w495199） -/
theorem affineHeightNat (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := affineHeightAdd (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith
/-- 将自然数的估计用于域中的数值常量。（原名 w353605） -/
theorem affineHeightNumeral (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := affineHeightNat n
/-- 用二次关系把根的两倍高度控制为根的高度加两个系数高度及误差。（原名 w072318） -/
theorem heightOfQuadraticRoot {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := affineHeightAdd (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]
/-- 四元组的射影高度至多是各坐标仿射高度之和。（原名 w019388） -/
theorem projectiveHeightLeSum (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp
/-- 逐项用参数的高度控制八次幂表示中每个坐标的高度。（原名 w918537） -/
theorem octicCoordinateHeight (x y : M) (j : Fin 4) :
    logHeight₁ (octicPoint x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := affineHeightNumeral (M := M) 2
  have a1 := affineHeightAdd x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have w560602 := logHeight₁_mul_le 2 (y ^ 2)
  have w531508 := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 w560602 w531508
  fin_cases j <;> simp [octicPoint, logHeight₁_pow, logHeight₁_neg] <;> linarith
/-- 用参数曲线的二次关系比较两个参数及辅助变量的高度。（原名 w438168） -/
theorem parameterHeightComparison (hx : x ≠ 0) (hy : y ≠ 0) (g : parameterRelation x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold parameterRelation at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := affineHeightNumeral (M := M) 2
  have a1 := heightOfQuadraticRoot (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := heightOfQuadraticRoot (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := affineHeightAdd (2 * x / (x + 1) ^ 2) (-2)
  have w560602 := affineHeightAdd (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have w531508 := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have w142267 := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := affineHeightAdd x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 w560602 w142267 a7
  rw [logHeight₁_inv] at w531508
  rw [← div_eq_mul_inv] at w142267
  constructor <;> linarith [logHeight₁_mul_le 2 x]
/-- 在分母为零或某个参数为八次单位根时，以域次数的三十六倍控制参数总高度。（原名 w020287） -/
theorem exceptionalParameterHeight (hx : x ≠ 0) (hy : y ≠ 0) (g : parameterRelation x y) (h : descentPolynomial (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := affineHeightNumeral (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := parameterHeightComparison hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [descentPolynomial, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := heightOfQuadraticRoot (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [heightOfQuadraticRoot (x := w) (a := 4) (b := 8) (by linear_combination h), affineHeightNumeral (M := M) 4, affineHeightNumeral (M := M) 8]
    · have := heightOfQuadraticRoot (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (parameterHeightComparison hy hx (exchangeParameters x y g)).1]
end
variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS
/-- 去掉指定集合及二进素位，分别用四阶与二阶零点估计得到斜率为 7/4 的根基上界。（原名 w046142） -/
theorem explicitCubicRadicalUpper {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : parameterRelation x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (w376869 : excludesOrderEight S (octicPoint x y)) : (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + v655071 (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := affineHeightAdd ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [affineHeightAdd (4 * x) 3, logHeight₁_mul_le 4 x, affineHeightNumeral (M := F) 3, affineHeightNumeral (M := F) 4, affineHeightNumeral (M := F) 7,
      affineHeightNumeral (M := F) 8]
  have f2 := finiteNonunitPlaces (2 : F) two_ne_zero
  have c1 := weightedCountUnion (· ∈ S) _ hS f2
  have c2 := (weightedCountLeHeight (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := valuationOfNonzero v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (affineHeightNumeral 2)
  have w004698 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      v655071 A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace w004698 : {v | A v}.Finite := w004698.subset fun v w573381 => (hA v).1 w573381
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v w573381 => by
    rw [hA, not_or, not_not] at w573381; exact w573381
  obtain ⟨Z, w512847⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨w985113, w137131⟩ : ∃ w985113 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, w985113 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have w051239 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w512847 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm, w340610⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at w340610
      exact w376869 v w651042 w340610
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (hPl v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hxm⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have w075897 : ∀ v, w985113 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v w573381
    obtain ⟨w057364, hlt⟩ := (w137131 v).1 w573381
    obtain ⟨w651042, h2⟩ := hoff v w057364
    obtain ⟨m, hm, hgm⟩ := (parityAwayFromTwo v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have w230147 := weightedCountLeHeight x 4 Z hx w051239
  have w860387 := weightedCountLeHeight x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have w344235 := weightedCountLeHeight _ 2 w985113 hg w075897
  rw [logHeight₁_inv] at w860387
  have hxf := finiteNonunitPlaces x hx
  have w179284 : {v | Z v}.Finite := hxf.subset fun v w573381 => ne_of_lt ((w512847 v).1 w573381).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v w573381 => ne_of_gt ((hPl v).1 w573381).2
  have hGf : {v | w985113 v}.Finite :=
    (finiteNonunitPlaces _ hg).subset fun v w573381 => ne_of_lt ((w137131 v).1 w573381).2
  have w798805 : {v | Pl v ∨ w985113 v}.Finite := (hPf.union hGf).subset fun v w573381 => w573381
  have w832939 : {v | Z v ∨ (Pl v ∨ w985113 v)}.Finite := (w179284.union w798805).subset fun v w573381 => w573381
  have w830737 : {v | A v ∨ (Z v ∨ (Pl v ∨ w985113 v))}.Finite := (w004698.union w832939).subset fun v w573381 => w573381
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ w985113 v)) := by
    intro v w573381
    by_cases w057364 : A v
    · exact Or.inl w057364
    right
    rcases w573381 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨w057364, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((w512847 v).2 ⟨w057364, hx1⟩)
      · refine Or.inr (Or.inr ((w137131 v).2 ⟨w057364, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := weightedCountMonotone _ _ w830737 hcov
  have h2 := weightedCountUnion A _ w004698 w832939
  have h3 := weightedCountUnion Z _ w179284 w798805
  have h4 := weightedCountUnion Pl w985113 hPf hGf
  push_cast at w230147 w860387 w344235
  linarith
/-- 参数可下降时比较 17/9 与 7/4 两个斜率。例外参数则直接用其高度估计。（原名 w443447） -/
theorem heightOfOcticBox {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : w295008 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : BoxCondition_2 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (w376869 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * v655071 (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w763331 : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ v655071 (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le w763331
  push_cast
  obtain ⟨σ, X, Y, l, hX, w597482, hl, hG, hs⟩ := parametrizeOctic _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : descentPolynomial (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := exceptionalParameterHeight (x := X) (y := Y) (by simpa using hX) (by simpa using w597482) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((octicPoint X Y j : M) : AlgebraicClosure F) = octicPoint (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := normalizedHeightPreserved F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (octicPoint X Y 0)⁻¹ * octicPoint X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((octicPoint X Y 0 : M) : AlgebraicClosure F)⁻¹ * (octicPoint X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (octicPoint X Y 0)⁻¹ (octicPoint X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [octicCoordinateHeight X Y 0, octicCoordinateHeight X Y j]
    have t := projectiveHeightLeSum ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * octicPoint X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := descendBothParameters _ X Y l hX w597482 hl hG hF ((descendAuxiliaryParameter _ X Y l hX w597482 hl hG hF).resolve_right e.1)
  -- 排除分母的零点及八次单位根后，两个参数都可以在原数域内选取。
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := descendWithChosenIndex _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map w597482) hl
    hG hs i
  have t := projectiveHeightLeSum (octicPoint x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • octicPoint x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (v655071 (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := heightOfQuadraticRoot (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [affineHeightNumeral (M := F) 2, affineHeightNumeral (M := F) 3]
    -- 记三次式的根基为 R。局部阶数给出 R 的上界，可分性给出下界，二者之差控制高度。
    have h1 := explicitCubicRadicalUpper hS hx hy g q (transferOrderExclusion S s π c x y i hπ hc e' w376869)
    have h2 := mul_le_mul_of_nonneg_right (hA _ separableRadicalCubic 3 _ 8 coefficientsRadicalCubic F rfl x
      (by rw [evalRadicalCubic]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int radicalCubic,
      degreeRadicalCubic, evalRadicalCubic, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [octicCoordinateHeight x y 0, octicCoordinateHeight x y 1, octicCoordinateHeight x y 2, octicCoordinateHeight x y 3, (parameterHeightComparison hx hy g).1]
open Arithmetic.V.w618655 Corollaries w832602.CSys LevelSeven.DegreeBounds in
/-- 集合外无低阶比值，且指定坐标没有八阶比值。分别对二择结论的两支给出同一高度界。（原名 w920736） -/
theorem heightFromOrderExclusions {s : Fin 4 → F} (p : IsNondegenerateZeroSum s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * v655071 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  -- 集合外的坐标比要么是单位，要么至少有七阶零点，故低阶计数只取集合内的素位。
  have h7 : smallOrderWeight s ≤ v655071 (· ∈ S) := weightedCountMonotone _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have w376869 : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v w573381 e => by
      obtain ⟨k, -, w568829⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v w573381 k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq w568829).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← w568829]
  refine (octicOrHeightBound F s p).elim (fun y => (heightOfOcticBox hS (transferPolynomialRadical (w110834 abcStatementRelativeInequalityAt_4)) i p.2.1 y w376869).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((w710386 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  -- 对例外分支留下的常数按迭代次数逐项估计，最后以第十三层增长函数盖住总和。
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * w949699 w365714 w602439 E.A0A 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (w949699 w365714 w602439 E.A0A e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := w205574 (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (w365714 e e n) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
      have b : Le 5 5 x (w602439 e e n) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
      have c : Le 5 10 x (E.A0A d (w365714 e e n)) :=
        .v350253 ((E.towerBoundAux_4 _ _).trans (w956406 9 _)) (by omega) (by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega)))
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize w949699 w365714 w602439 E.A0A 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by (repeat' first | exact Le.mono (by with_reducible assumption) (by omega) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.algebraMapIdentity (by omega))
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (w080053 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)
omit hS in
/-- 系数为单位的素位上，幂项之比的阶数是指数的倍数。用指数下界排除低阶，再用指数异于八排除八阶。（原名 w973136） -/
theorem heightOffCoordinatePlanes (N : ℕ) (h7 : 7 ≤ N) (w376869 : N ≠ 8) (c x : Fin 4 → F) (p : IsNondegenerateZeroSum fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (v655071 fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  -- 先取逐点 N 次幂，再剥离系数，得到逆系数向量和四项向量的乘积。
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (heightFromOrderExclusions (w900915 c0) p 0 fun v w573381 k hk => ?_))
  have g := fun j => v455516 h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) w573381
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 w376869, fun j => (g j).1⟩
end Arithmetic.FourTermBounds
end
end

namespace Arithmetic.PlaneOctic
/- P.M71664 与 P.M20912 中四项幂方程的结论。 -/
/-- 对所有坐标非零的情形应用上界，再通过分裂论证涵盖存在零坐标的情形。（原名 w646867） -/
theorem fourTermBound : OffLines :=
  splitVanishingTerm (fun _ _ _ N hN h8 c x h => FourTermBounds.heightOffCoordinatePlanes N hN h8 c x h)
end Arithmetic.PlaneOctic
