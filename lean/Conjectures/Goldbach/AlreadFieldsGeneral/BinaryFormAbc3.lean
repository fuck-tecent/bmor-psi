import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M42504 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 取logAux_25为Real.log (3 * finrankExp F)。 -/
def logAux_25 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExp F)
/-- 取对数定义logFinrank_3。 -/
def logFinrank_3 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDiscriminant F
/-- 由eval构造evalInl。 -/
def evalInl {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvPolyAux_46 j G)
/-- 要求对数非负。 -/
def NumberFieldLogCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧ 2 ≤
    finrankExp F ∧
  logAux_25 F ≤ 2 * logFinrank_3 F ∧ 1 ≤ logFinrank_3 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))
/-- 要求对数非负。 -/
def NumberFieldNormFinrankCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ normFinrank x ∧ normFinrank x ≤ localHeight x ∧ normFinrank (x * y) = normFinrank x + normFinrank y ∧
  (∀ k : ℕ, normFinrank (x ^ k) = k * normFinrank x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x
/-- 要求对数的上界。 -/
def NumberFieldLogCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ logFinrank_7 q r F H
/-- 要求所需的a₁存在。 -/
def NumberFieldInfinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logAux_25 F
/-- 要求所需的β存在。 -/
def NumberFieldLogCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ localHeight s₀ ≤ 2 * logAux_25 F ∧
    r * localHeight β ≤ localHeight y - normFinrank y + r * logAux_25 F ∧ localHeight (y * ζ ^ r) ≤ normFinrank y + 2 * r * logAux_25 F
/-- 要求所需的u存在。 -/
def NumberFieldLogCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    localHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ localHeight y' ≤ localHeight y + (r ^ 4 + 1) * logAux_25 F ∧
    (∀ j, localHeight (u j) ≤ normFinrank y + logAux_25 F) ∧ localHeight (∏ j, u j ^ (ex r j - 1)) ≤
        normFinrank y + r ^ 4 * logAux_25 F ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - Arithmetic.F.uniqueFactorizationMonoidAux (Ideal.span {y}) / finrank ℚ F ≤
      normFinrank (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)
/-- 要求所需的ζ'存在。 -/
def NumberFieldInfinitePlaceCond_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    localHeight ζ' ≤ localHeight φ + logAux_25 F ∧ localHeight ρ' ≤ localHeight β + localHeight s₀ + logAux_25 F
/-- 要求所需的s'存在。 -/
def NumberFieldInfinitePlaceCond_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ localHeight M ≤ 2 * logAux_25 F ∧ localHeight t' ≤ localHeight x + logAux_25 F ∧
    localHeight s' ≤ localHeight y + 3 * logAux_25 F
/-- 要求所需的j存在。 -/
def NumberFieldMvPolyCond_66 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 ∧ eval ![x, y] (mvPolyAux_46 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    localHeight x ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧
    localHeight y ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F ∧
    localHeight (eval ![x, y] (mvPolyAux_46 j G)) ≤ H + Real.log (q + 1) + q *
             (AbcStatement.ht ((a : F) / b) + logAux_25 F) ∧
    Arithmetic.F.uniqueFactorizationMonoidAux (Ideal.span {eval ![x, y] (mvPolyAux_46 j G)}) / finrank ℚ F ≤
        truncatedRadical q G a b + logAux_25 F ∧
    ∀ i, localHeight ((mvPolyAux_46 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
/-- 汇集rel、shift等数据。 -/
structure NumberFieldMvPolyRelInfinite {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K (mvPolyAux_46 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvPolyAux_46 j G) ≠ 0
  iffBasicOpen : evalInl j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, localHeight ((mvPolyAux_46 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : localHeight s₀ ≤ 2 * logAux_25 F ∧ localHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ localHeight M ≤ 2 * logAux_25 F
  value : localHeight (evalInl j G z) ≤ H + Real.log (q + 1) + q * (h + logAux_25 F)
  point : localHeight (z (.inl 0)) ≤ h + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧ localHeight (z (.inl 1)) ≤
      h + logAux_25 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank (z (.inl 0))
  unit : r * localHeight (z (.inl 2)) ≤ localHeight (evalInl j G z) - normFinrank (evalInl j G z) + r * logAux_25 F ∧
    localHeight (z (.inl 3)) ≤ normFinrank (evalInl j G z) + 2 * r * logAux_25 F
  mvP4 : K * normFinrank (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * normFinrank
      (evalInl j G z) - N - logAux_25 F) ≤
    normFinrank (z (.inl 7))
  hInlBound : localHeight (z (.inl 7)) ≤ K * localHeight (z (.inl 0)) + normFinrank
      (evalInl j G z) + r ^ 4 * logAux_25 F
  sizes : localHeight (z (.inl 4)) ≤ localHeight (z (.inl 7)) + logAux_25 F ∧ localHeight (z (.inl 5)) ≤
      localHeight (z (.inl 2)) + 3 * logAux_25 F ∧
    localHeight (z (.inl 6)) ≤ localHeight (evalInl j G z) + (r ^ 4 + 1) * logAux_25 F ∧
    localHeight (z (.inl 8)) ≤ localHeight (z (.inl 1)) + 3 * logAux_25 F ∧ localHeight (z (.inl 9)) ≤
             localHeight (z (.inl 0)) + logAux_25 F ∧
    ∀ i, localHeight (z (.inr i)) ≤ normFinrank (evalInl j G z) + logAux_25 F
/-- 要求所需的j存在。 -/
def NumberFieldMvPolyCond_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    NumberFieldMvPolyRelInfinite q r K G H (AbcStatement.ht ((a : F) / b)) (truncatedRadical q G a b) j z s₀ n₀ M
/-- 要求mvPolyAux_46。 -/
def NumberFieldMvPolyCond_60 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      logFinrank_7 q r F H ≤ h →
  NumberFieldMvPolyRelInfinite q r K G H h N j z s₀ n₀ M →
  NumberFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) h N (normFinrank (evalInl j G z)) (logFinrank_7 q r F H) z s₀ n₀ M
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open Arithmetic.AllDegreesForm
/-- 由hr推出该结论。 -/
theorem arithAllDegreesForm_38 (hE : NumberFieldLogCond_17) (hR : NumberFieldMvPolyCond_75) (hF : NumberFieldMvPolyCond_60) :
    NumberFieldMvPolyCond_14 := by
  intro F _ _ q r K G H a b hr hG hH hc hb hvAux hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hvAux ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
/-- 由多项式不等式推出指数的上界。 -/
private lemma expStrictBound_8 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith
/-- 由norm_num推出对数的上界。 -/
private lemma logStrictBound_5 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_8
/-- 由线性关系推出对数的上界。 -/
private lemma logStrictBound_4 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [expStrictBound_8])
/-- 由finrank_pos推出维数的上界。 -/
private lemma rkBd28 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos
/-- 改写后证明logRootDiscriminant非负。 -/
private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
/-- 由线性关系推出logAux_25恒等式。 -/
private lemma logEq_88 (F : Type) [Field F] [NumberField F] :
    logAux_25 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [rkBd28 F]
  unfold logAux_25 finrankExp
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring
/-- 由多项式不等式推出NumberFieldLogCond_3。 -/
theorem finrankBoundValueNonneg : NumberFieldLogCond_3 := by
  intro F _ _
  have hd := rkBd28 F
  have hL := valueNonneg_11 F
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprodA : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg hLogEqBy hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExp
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
    nlinarith
  · rw [logEq_88]
    unfold logFinrank_3
    nlinarith [logStrictBound_5]
  · unfold logFinrank_3
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1Aux : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1Aux.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [logStrictBound_4, mul_nonneg hLogEqBy hlq]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace NumberFieldNormFinrankCond
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明Arithmetic.intHt恒等式。 -/
theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic.F.NormEqProdEmbeddingsHxy.absNormBound x hx
  unfold Arithmetic.intHt
  rw [max_eq_right h1]
/-- 改写后证明对数恒等式。 -/
theorem logEqFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [normEqInfinitePlace x hx, mul_div_cancel₀ _ hd.ne']
/-- 改写后证明秩恒等式。 -/
theorem arithEqLog_2 (x : 𝓞 F) (hx : x ≠ 0) :
    normFinrank x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold normFinrank
  rw [normEqInfinitePlace x hx]
end NumberFieldNormFinrankCond
open NumberFieldNormFinrankCond in
/-- 改写后证明该结论。 -/
theorem finrankFinrankPos_5 : NumberFieldNormFinrankCond := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic.F.finrankBoundFinrankNonneg F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, logEqFinrank x hx⟩
  · rw [arithEqLog_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [arithEqLog_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [arithEqLog_2 x hx, arithEqLog_2 y hy, arithEqLog_2 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [arithEqLog_2 x hx, arithEqLog_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
namespace NumberFieldLogCond_17
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLePow_66 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diffExp : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith
end NumberFieldLogCond_17
/-- 由多项式不等式推出该结论。 -/
theorem finrankFinrankPos_13 (hC : NumberFieldLogCond_3) : NumberFieldLogCond_17 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, diffExp⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLdNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := NumberFieldLogCond_17.logLePow_66 q r hr
  have step1A : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold logFinrank_3
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have step2Core : logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) ≤ logFinrank_7 q r F H := by
    unfold logFinrank_7
    rw [show (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) = logFinrank_3 F from rfl]
    nlinarith
  exact (diffExp q).trans (step1A.trans (step2Core.trans step3))
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace NumberFieldInfinitePlaceCond_15
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this
/-- 由多项式不等式推出localHeight的上界。 -/
theorem logBound_46 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : localHeight x ≤ Real.log C + Real.log K := by
  unfold localHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (houseLeR _ (by positivity) h))
/-- 由线性关系推出对数的上界。 -/
theorem logBound_296 (hμ : 2 ≤ finrankExp F) : Real.log (finrankExp F) ≤ logAux_25 F :=
  Real.log_le_log (by linarith) (by linarith)
omit [NumberField F] in
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_223 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]
/-- 改写后证明差的上界。 -/
theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _
end NumberFieldInfinitePlaceCond_15
open NumberFieldInfinitePlaceCond_15 in
/-- 由多项式不等式推出该结论。 -/
theorem logBoundLeMaxLeft (hR : NumberFieldInfinitePlaceCond) (hC : NumberFieldLogCond_3) : NumberFieldInfinitePlaceCond_15 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have diffExp := logBound_296 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logBound_46 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((houseBound _ w).trans (le_max_right _ _))
          (by linarith))
    have e : localHeight φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExp F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (houseBound (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (houseBound (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hprodA := mulEq_223 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hprodA
      have hsub := subLeMax w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [mulEq_223] at hsub
      have hr := hc w
      have filter54 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have kAux : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hConstEqZero : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + finrankExp F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr filter54]
      have key2Core : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExp F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have prodEqMul : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have maxLeMaxRightMap : finrankExp F * w (β : F) ≤
          finrankExp F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans prodEqMul) (by linarith)
      have modelA : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logBound_46 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : localHeight β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : localHeight s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have e3A : logAux_25 F = Real.log (3 * finrankExp F) := rfl
    linarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

/- P.M62111 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
namespace NumberFieldInfinitePlaceCond_14
variable {F : Type} [Field F] [NumberField F]
/-- 由house推出共轭绝对值的上界。 -/
theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_45 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])
/-- 由Real.log_le_log推出localHeight的上界。 -/
theorem logBound_76 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : localHeight x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_375 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    localHeight x ≤ Real.log B + localHeight y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc localHeight x ≤ Real.log (B * max 1 (house (y : F))) :=
        logBound_76 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + localHeight y := Real.log_mul (by linarith) (by linarith)
/-- 逐步推得Ideal.span不等。 -/
theorem idealNeFractionalIdeal (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExp F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logAux_25 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExp F) ^ finrank ℚ F := by
            rw [logAux_25, ← Real.log_pow, Real.exp_log (by positivity)]
end NumberFieldInfinitePlaceCond_14
open NumberFieldInfinitePlaceCond_14 in
/-- 由多项式不等式推出该结论。 -/
theorem hnormFractionalIdeal (hB : NumberFieldFractionalIdealCond) (hR : NumberFieldInfinitePlaceCond) (hC : NumberFieldLogCond_3) :
    NumberFieldInfinitePlaceCond_14 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := idealNeFractionalIdeal x y hx (by linarith) hN
  obtain ⟨u, hIntegerEq_2, hu⟩ := hB F _ (fun _ => 3 * finrankExp F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerEq_2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExp F with fractionalIdeal_5
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logAux_25 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h9Aux : house (M : F) ≤ (3 * μ) ^ 2 :=
      houseLeR _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc localHeight M ≤ Real.log ((3 * μ) ^ 2) := logBound_76 M (one_le_pow₀ (by linarith)) h9Aux
      _ = 2 * logAux_25 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      houseLeR _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (houseBound w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := logBound_375 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (mulLeAdd_45 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hHouse_8 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hHouse_8 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine houseLeR _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (houseBound w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := logBound_375 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明求值恒等式。 -/
private theorem mvPolyEq_5 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegAux : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNeA
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNeA)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdegAux]
  ring
/-- 改写后证明求值非零。 -/
private theorem evalNeZero_23 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (hvAux : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have periodPair : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [periodPair]
  rw [mvPolyEq_5 hG, mvPolyEq_5 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hvAux h1.symm
/-- 由线性关系推出localHeight的上界。 -/
private theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    localHeight x ≤ Real.log B := by
  unfold localHeight
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this
/-- 逐步推得localHeight的上界。 -/
private theorem hBoundAux_4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    localHeight x ≤ H := by
  unfold localHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H
/-- 用反证法证明该结论。 -/
theorem hcoeffHnorm_2 (hB : NumberFieldInfinitePlaceCond_10) (hC : NumberFieldLogCond_3) (hSC : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_26)
    (hSA : Arithmetic.HomogSquarefreeCond.MvPolyHomogCond_17) (hSK : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_27)
    (hV : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_17)
    (hR : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_23) (hTS : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_19)
    (hTsubH : Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_28) : NumberFieldMvPolyCond_66 := by
  intro F _ _ q G H a b hG hH hcoeff hb hvAux hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, hOverBd, hnorm⟩ := hB F a b hb
  set h := AbcStatement.ht ((a : F) / b)
  set μ := finrankExp F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hG0Aux : G ≠ 0 := by rintro rfl; simp at hvAux
  have hMinpolyEq_3 : 0 < μ := by linarith
  have hLog3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEq_23 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have hL0Aux : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have listHeightLog : 0 ≤ h := by linarith
  have hLogBound_43 : Real.log (3 * μ * Real.exp h) = logAux_25 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp listHeightLog]
  have hLogEqBy_182 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul hMinpolyEq_3.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (hOverBd w).1
  obtain ⟨j, hj, hGj, hwx⟩ := hSC F q G hG0Aux hG a₁ b₁ _ hLogEqBy_182
  obtain ⟨-, hInfinitePlace_24, hInfinitePlace_23, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have hvalAux : eval ![a₁ + j * b₁, b₁] (mvPolyAux_46 j G) = eval ![a₁, b₁] G := hInfinitePlace_24 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := evalNeZero_23 hG hb₁ hab hvAux
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hspanA : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have hjR : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCoeffEqHBound : ∀ i, localHeight (G.coeff i) ≤ H := fun i => hBoundAux_4 hH (hcoeff i)
  have finsuppSingle_53 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → localHeight c ≤
      h + logAux_25 F :=
    fun c hc => (logBound_46 hB1 hc).trans hLogBound_43.le |>.trans (by linarith)
  have ha₁ : localHeight a₁ ≤ h + logAux_25 F := finsuppSingle_53 a₁ fun w => (le_max_left _ _).trans (hOverBd w).2
  have hAddEqLeMaxRight : localHeight b₁ ≤ h + logAux_25 F := finsuppSingle_53 b₁ fun w => (le_max_right _ _).trans (hOverBd w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hAddEqLeMaxRight, ?_,
      ?_, ?_, ?_⟩
  · show Arithmetic.HomogSquarefreeCond.rangeCoeff (Arithmetic.HomogSquarefreeCond.mvPDvdEval (j : 𝓞 F) G) 0 1 ≠ 0
    rw [hInfinitePlace_23]
    exact hGj
  · rw [hvalAux]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hOverBd w).2
      have hBBound_6 := (le_max_right _ _).trans (hOverBd w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (logBound_46 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hLogBound_43]
    linarith [Real.log_le_log (by positivity) hjR]
  · rw [hspanA]; exact hnorm
  · rw [hvalAux]
    refine (hV F q G H a₁ b₁ hG hH hCoeffEqHBound).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ hAddEqLeMaxRight]
  · have hradAux := hR F q (Arithmetic.HomogSquarefreeCond.mvPDvdEval (j : 𝓞 F) G) _ _ hb₁
      (show Arithmetic.HomogSquarefreeCond.rangeCoeff _ _ _ ≠ 0 by rw [hInfinitePlace_24]; exact hv₁)
    rw [hTsubH, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hspanA] at hradAux
    rw [div_le_iff₀ hDPos]
    have : truncatedRadical q G a b = Arithmetic.HomogSquarefreeCond.heightOneSpectrumIntValuation q G a b := rfl
    rw [this]
    exact hradAux.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hCoeffEqHBound i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 逐点验证求值恒等式。 -/
private theorem evalEq_286 {R : Type} [CommRing R] {r : ℕ} (z : ArithAllDegreesFormCarrier r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : ArithAllDegreesFormCarrier r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : ArithAllDegreesFormCarrier r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]
/-- 改写后证明乘积至少为一。 -/
private theorem oneLeProd_5 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))
/-- 由多项式不等式推出秩的上界。 -/
private theorem cLeNormFinrank (hL : NumberFieldNormFinrankCond) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        normFinrank x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have diffExp : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [diffExp] at key
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem hcoefHlead : ∀ (_ : NumberFieldLogCond_3) (_ : NumberFieldNormFinrankCond) (_ : NumberFieldMvPolyCond_66) (_ : NumberFieldLogCond_6)
    (_ : NumberFieldLogCond_4) (_ : NumberFieldInfinitePlaceCond_15) (_ : NumberFieldInfinitePlaceCond_14), NumberFieldMvPolyCond_75 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hcoefCore hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogLeLx, hLogBound_51, hnorm, hLLeY, hradAux, hSubringClosure⟩ :=
    hP F q G H a b hG hH hcoefCore hb hab hh
  set Y := eval ![x, y] (mvPolyAux_46 j G) with hAlgebraMapEqAeval
  obtain ⟨β, ζ, s₀, hMulEq_44, hs₀, hInfinitePlace_25, hPowEqMulBound, hInfinitePlace_26⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hInfinitePlace_27, hLiouville, hlu, hInfinitePlace_22, hSphereMem, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have finsuppSingle_54 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hConstEqZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) finsuppSingle_54
  have hPowEq_44 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    oneLeProd_5 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hHsplit, hHsplit_2⟩ := hS F β ζ s₀ (x ^ K * ψ) hMulEq_44 hConstEqZero hPowEq_44
  obtain ⟨s', t', M, hrootsAux_8, hM0Aux, hMDivisibility_2, hlt', hAddEq_26⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hLogEq_8 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank x :=
    cLeNormFinrank hL x hx0 _ fun w => (hw w).2
  have hlφ : normFinrank (x ^ K * ψ) = K * normFinrank x + normFinrank ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) finsuppSingle_54).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hPowEqBy_193 : localHeight (x ^ K * ψ) ≤ K * localHeight x + localHeight ψ := by
    linarith [(Arithmetic.F.finrankBoundFinrankNonneg F (x ^ K) ψ).1, Arithmetic.F.powLeMul_21 Arithmetic.F.finrankBoundFinrankNonneg x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      iffBasicOpen := hY
      ne := ⟨hs₀, hn₀, hM0Aux, hx0, hConstEqZero⟩
      coeff := hSubringClosure
      const := ⟨hInfinitePlace_25, hInfinitePlace_27, hMDivisibility_2⟩
      value := hLLeY
      point := ⟨hLogLeLx, hLogBound_51, hLogEq_8⟩
      unit := ⟨hPowEqMulBound, hInfinitePlace_26⟩
      mvP4 := ?_
      hInlBound := ?_
      sizes := ⟨hHsplit, (by linarith : localHeight ρ' ≤ localHeight β + 3 * logAux_25 F), hLiouville, hAddEq_26, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvPolyAux_33, evalEq_286, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hAlgebraMapEqAeval]
    · rw [← hMulEq_44]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hrootsAux_8
  · show K * normFinrank x + ((1 - 2 / (r : ℝ)) * normFinrank Y - truncatedRadical q G a b - logAux_25 F) ≤
      normFinrank (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show localHeight (x ^ K * ψ) ≤ K * localHeight x + normFinrank Y + r ^ 4 * logAux_25 F
    linarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

/- P.M51874 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
open scoped nonZeroDivisors
namespace NumberFieldLogCond_4
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_238 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    localHeight x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)
/-- 改写后证明指数的上界。 -/
theorem expBound_26 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (localHeight x) := by
  rw [localHeight, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (Arithmetic.F.NormEqProdEmbeddingsHxy.normLeHouse _ _).trans (le_max_right _ _)
/-- 改写后证明绝对范数的上界。 -/
theorem idealLeFinrank (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _
/-- 由多项式不等式推出所需的u存在。 -/
theorem uNeIdeal (hB : NumberFieldFractionalIdealCond) (hC : NumberFieldLogCond_3) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      localHeight u ≤ logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logAux_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have hIdealEqPosOfNeZero_2 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hIdealEqPosOfNeZero_2
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hIdealEqPosOfNeZero_2
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Aux : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hSupportEqBy_2, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, hIntegerEq_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hSupportEqBy_2
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hupAux : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExp F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExp F * t := by nlinarith
  have hLogEq_5 : Real.log (3 * finrankExp F * t) =
      logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, logAux_25]
    ring
  have hspCore : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerEq_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspCore
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, hLogEq_5 ▸ logBound_238 u hB1 hupAux, hMatrixBound_9, ?_⟩
  have hnorm := idealLeFinrank u hupAux
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logAux_25 F := by rw [Real.log_pow, logAux_25]
omit [NumberField F] in
/-- 改写后证明乘积至少为一。 -/
theorem oneLeProd_3 {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)
end NumberFieldLogCond_4
open NumberFieldLogCond_4 in
/-- 清分母后证明NumberFieldLogCond_4。 -/
theorem arithAux_133 : NumberFieldFractionalIdealCond → Arithmetic.F.PairwiseCoprimeCond → NumberFieldLogCond_3 → NumberFieldNormFinrankCond →
    NumberFieldLogCond_4 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (APF.PPM.RadicalEqProdPrimeFactorsRadical.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceEq_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hAlgebraMapBound_8 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceEq_2 j))
  choose u m hu0 hum hw1 hlh hm0 hmdCore using fun j => uNeIdeal hB hC (U j) (hU j)
  have indepAux_45 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * normFinrank y := by
    rw [← Arithmetic.F.normFinrankEqLog]
    exact (hL F y y hy hy).2.2.2.2
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * normFinrank y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _
    rw [← indepAux_45]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast Arithmetic.F.sumLePow_8 hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with idealAux_79
  have hIdealEqBy_19 : 0 < Ideal.absNorm m' := by
    rw [idealAux_79, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have hNeEqDistinct : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have hLogEqBy_116 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * logAux_25 F) := by
    have diffExp : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [idealAux_79, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [diffExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logAux_25 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdCore j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logAux_25 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, hn0Aux, hAbsNorm_10, -, hAbsNorm_9, -, -⟩ := uNeIdeal hB hC m' hNeEqDistinct
  have hLogEqBy_166 : localHeight n₀ ≤ ((r : ℝ) ^ 4 + 1) * logAux_25 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * logAux_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hspanA : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, idealAux_79, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have argumentAux_7 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hspanA,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [hAbsNorm_10]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := argumentAux_7
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (localHeight n₀) * Real.exp (localHeight y) := by
    intro w
    have hP := oneLeProd_3 w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (expBound_26 w n₀) (expBound_26 w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have hAddEqBy_83 : localHeight y' ≤ localHeight n₀ + localHeight y := by
    have h := logBound_238 y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F n₀ 0).2.2.2.1)
          (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ normFinrank y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ hAy
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hAlgebraMapBound_8 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hAlgebraMapBound_8 j) (Nat.one_le_cast.2 (hex j))
  have finsuppSingle_54 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', hn0Aux, hu0, hy', hLogEqBy_166, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1]
  · refine (Arithmetic.F.prodLeSum_4 Arithmetic.F.finrankBoundFinrankNonneg Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * localHeight (u j) ≤
        (ex r j : ℝ) * logAux_25 F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        (add_nonneg) hℓ (div_nonneg (hAlgebraMapBound_8 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * localHeight (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (logAux_25 F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * logAux_25 F ≤ (r : ℝ) ^ 4 * logAux_25 F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        normFinrank y := by
      rw [div_le_iff₀ hd, mul_comm]; exact hAy
    linarith
  · have hF : Arithmetic.F.normFinrank (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * normFinrank (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ finsuppSingle_54 finsuppSingle_54).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        Arithmetic.F.normFinrank (∏ j, u j ^ (ex r j - 1)) := by
      rw [Arithmetic.F.normFinrankEq u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ Arithmetic.F.normFinrank (u j) := by
        rw [Arithmetic.F.normFinrankEqLog, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [indepAux_45] at key
    have e : (1 - 2 / (r : ℝ)) * normFinrank y - Arithmetic.F.uniqueFactorizationMonoidAux (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * normFinrank y) - Arithmetic.F.uniqueFactorizationMonoidAux (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

/- P.M47644 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 要求map恒等式。 -/
def MvPolyMvPolyCond_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R)
      (s₀ n₀ M : R) (i : Fin 5),
    map f (mvPolyAux_33 r K G s₀ n₀ M i) = mvPolyAux_33 r K (map f G) (f s₀) (f n₀) (f M) i
/-- 要求mvPolyAux_33的上界。 -/
def NumberFieldMvPolyCond_84 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
      (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, localHeight (G.coeff c) ≤ o) → r * localHeight s₀ ≤ o → localHeight n₀ ≤ o → localHeight M ≤ o →
    ∀ i, (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, localHeight ((mvPolyAux_33 r K G s₀ n₀ M i).coeff c) ≤ 2 * o
/-- 要求乘积的上界。 -/
def NumberFieldExpCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), localHeight (x * y) ≤ localHeight x + localHeight y ∧ normFinrank x ≤ localHeight x
/-- 要求幂非零。 -/
def PrimeIsUnitCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittField p) (a : ι) (E : ℕ), 0 < n →
      IsUnit (z a) →
    ev (ResGeo.PFC p) (fun _ : ι => n) z (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X a ^ E)) ≠ 0
/-- 要求存在性。 -/
def NumberFieldMvPolyCond_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q →
      G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 → 0 ≤ B →
    (∀ i, localHeight ((mvPolyAux_46 j G).coeff i) ≤ B) →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 (mvPolyAux_46 j G) + w * Polynomial.derivative (polynomialAux_7 (mvPolyAux_46 j G)) =
          Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B + 1)
/-- 要求所需的θ存在。 -/
def NumberFieldPrimeCond_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittField p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
        G.IsHomogeneous q →
    u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
        IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ wittVectorSubfield_16) → ∃ θ : Fin q → WittField p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvPolyAux_67 (σ (eval ![0, 1] G)) θ
/-- 由kf构造arithAllDegreesForm_5。 -/
def arithAllDegreesForm_5 (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  arithAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n
/-- 用幂运算定义maxCandidateOrder_2。 -/
def maxCandidateOrder_2 (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxCandidateOrder q n) ^ 5 * (3 * submMaxBeta q s (cardMaxCandidateOrder s q n) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) + 9 + B
      (arithAllDegreesForm_5 s memSupportIffCoeffSum kf q n)) +
    B (arithAllDegreesForm_5 s memSupportIffCoeffSum kf q n)
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M16624 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond Arithmetic.HomogSquarefreeCond.MonicCond
/-- 由maxCandidateOrder_2构造factorialAux_48。 -/
def factorialAux_48 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  maxCandidateOrder_2 B (arithMonicCond q) (sizeDepthFactorial q) (arithMonicCond_5 q) q n
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M96667 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF MvPolynomial NumberField Arithmetic.modularCard
open Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_56 (mulLeAdd_3 houseCanonicalEmbeddingEq endAux_5 valueEqZero_33 powLeMul)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
namespace NumberFieldMvPolyCond_84
section Degree
variable {R : Type} [CommRing R]
/-- 取xPowEqMonomial为![.inl 0, .inl 1]。 -/
abbrev xPowEqMonomial (r : ℕ) : Fin 2 → ArithAllDegreesFormCarrier r := ![.inl 0, .inl 1]
/-- 由prod推出inr。 -/
theorem inrMvPoly (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (ArithAllDegreesFormCarrier r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _
/-- 由isHomogeneous_X推出乘积的上界。 -/
theorem mvPolyBound_6 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le
/-- 由整数约束推出mvPolyAux_33的上界。 -/
theorem mvPolyLePow_7 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := HomogSquarefreeCond.PrimeCharPCond_16.logBound_66 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_one]
    have hC : (C n₀ * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((inrMvPoly r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (inrMvPoly r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)
end Degree
section MvPolyAlgebraicIndependent
variable {R : Type} [CommRing R] {r : ℕ}
/-- 由fin_cases推出Function.Injective。 -/
theorem injectiveAux_80 : Function.Injective (xPowEqMonomial r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
/-- 分情形证明系数恒等式。 -/
theorem renameEq_23 (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    (rename (xPowEqMonomial r) G).coeff c = 0 ∨ ∃ u, (rename (xPowEqMonomial r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (xPowEqMonomial r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ injectiveAux_80 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)
/-- 由hu推出系数为零。 -/
theorem renameEqZero (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ)
    (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hc : c x ≠ 0) :
        (rename (xPowEqMonomial r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc
/-- 由hi推出不属于Set.range。 -/
theorem inlNotMemRange {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : ArithAllDegreesFormCarrier r) ∉ Set.range (xPowEqMonomial r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all
/-- 由定义得MvPolynomial恒等式。 -/
theorem mvPolyEqMonomial_8 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl
/-- 改写后证明属于MvPolynomial。 -/
theorem mvPolyEqMonomial_10 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]
end MvPolyAlgebraicIndependent
section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 由线性关系推出系数的上界。 -/
theorem renameLeAdd_2 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, localHeight (G.coeff c) ≤ o) (α : 𝓞 F) (m : ArithAllDegreesFormCarrier r →₀ ℕ) (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hm : m x ≠ 0) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((C α * rename (xPowEqMonomial r) G - monomial m 1).coeff c) ≤ localHeight α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [renameEqZero G m x hx hm, mul_zero, zero_sub, houseCanonicalEmbeddingEq, endAux_5]
    linarith [valueNonneg_7 α]
  · rw [sub_zero]
    refine (mulLeAdd_3 _ _).trans (add_le_add le_rfl ?_)
    rcases renameEq_23 G c with h | ⟨u, h⟩
    · rw [h, valueEqZero_33]
      exact ho
    · rw [h]
      exact hG u
/-- 改写后证明系数非正。 -/
theorem monomialNonpos (m₁ m₂ c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]
/-- 改写后证明系数的上界。 -/
theorem monomialBound {m₁ m₂ : ArithAllDegreesFormCarrier r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤
             localHeight k := by
  have hk := valueNonneg_7 k
  have haddAux (p p' : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, haddAux, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]
/-- 化简后证明系数的上界。 -/
theorem mvPolyBound_23 {x y z w : ArithAllDegreesFormCarrier r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((X x * X y + X z * X w - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ localHeight k := by
  simp only [mvPolyEqMonomial_8, monomial_mul_monomial, one_mul]
  refine monomialBound (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this
end Coeff
end NumberFieldMvPolyCond_84
open NumberFieldMvPolyCond_84 in
/-- 由多项式不等式推出该结论。 -/
theorem systemAux_3 : NumberFieldMvPolyCond_84 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨mvPolyLePow_7 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : localHeight s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [valueNonneg_7 s₀]
  have hsr : localHeight (s₀ ^ r) ≤ o := (powLeMul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 3)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvPolyEqMonomial_10, ← pow_one (X (Sum.inl 6 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 6)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvPolyEqMonomial_10, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvPolyEqMonomial_8]
    exact (monomialNonpos _ _ c).trans (by linarith)
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) M c).trans ?_
    linarith
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M31223 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 逐点定义funcGtCardEq。 -/
def funcGtCardEq {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R :=
        Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2
/-- 按条件分段定义matrixAux_109。 -/
def matrixAux_109 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) :
    Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0
/-- 汇集e、map等数据。 -/
structure ClosedSubMatrixActData (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) =
      (e ι S).map (matrixAux_109 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) =
      (e κ S).comap (matrixAux_109 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  scale : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale t S) = T.scale t (e ι S)
/-- 要求所需的T'存在。 -/
def ClosedCond_3 : Prop := ∀ (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : CSys, Nonempty (ClosedSubMatrixActData T T' n)
/-- 要求所需的a'存在。 -/
def ClosedSubgroupEquivCond : Prop := ∀ (T T' : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI)), ∃ a' : T'.Action (renamingGroup MAI), ∀ g ι [Fintype ι] (S : T'.Sub ι),
      h.e ι (a'.app g S) = a.app g (h.e ι S)
/-- 汇集e、logAbs等数据。 -/
structure BasisBoundedLatticeHomSubActData {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ)
    (N : FMS.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  logAbs : ∀ {ι} [Fintype ι] (S : N.Sub ι), FMS.rank (e ι S) = Fintype.card n * FMS.rank S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) =
      (e ι S).map (funcGtCardEq b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) =
      (e κ S).comap (funcGtCardEq b t)
  gEqInl : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S
/-- 要求所需的N存在。 -/
def BasisCond : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽)
  (M : FMS.{0} ℚ), ∃ N : FMS.{0} 𝔽, Nonempty (BasisBoundedLatticeHomSubActData b M N)
/-- 汇集b、b_eq等数据。 -/
structure NumberFieldBasisFinrankActData (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : GsGeo 𝔽
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  zEqW : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SMS.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)
/-- 要求Nonempty。 -/
def BasisCondNumberFieldCond : Prop := BasisCond →
    ∀ (A : GsGeo ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumberFieldBasisFinrankActData A 𝔽 ω)
section BirationalData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 要求Fintype等条件同时成立。 -/
def NumberFieldBasisFinrankActData.SubCond_3 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.StepGen S → A.StepGen (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.StepGen U → E.B.StepGen (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.StepGen S' ∧ RLat.rkDist S S' < ε
/-- 要求A.localReal恒等式。 -/
def NumberFieldBasisFinrankActData.PrimesSubCond_9 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localReal ℓ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S)
/-- 按条件分段定义matrixFinrank。 -/
def matrixFinrank (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (AlgClosZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.rkBd (ω i.2) else 0
/-- 由A.red构造polyE。 -/
def NumberFieldBasisFinrankActData.polyE (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)
/-- 要求秩恒等式。 -/
def NumberFieldBasisFinrankActData.PairSubCond : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FMS.rank (M := (A.res π.1).M) (E.polyE π S) = FMS.rank S
/-- 要求Fintype等条件同时成立。 -/
def NumberFieldBasisFinrankActData.PairSubCond_2 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.polyE π ((E.B.act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (E.polyE π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.polyE π S).map (t.map π.rkBd) ≤ E.polyE π (S.map (mvPolyFractionRing t))) ∧
  ∀ U, E.polyE π (E.ext Unit U) = A.red π.1 U
/-- 要求属于A.res。 -/
def NumberFieldBasisFinrankActData.PrimesMatrixCond_9 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittField P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((E.polyE ⟨P, τ⟩ S).map (matZ _ t)) ≤
      A.localReal P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end BirationalData
/-- 要求该结论。 -/
def NumberFieldBasisCond_5 (Q : ∀ {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω → Prop) : Prop :=
  ∀ (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω), Q E
/-- 要求秩恒等式。 -/
def NumberFieldNormFinrankCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * localHeight a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * intHt q) → ∀ a, a ≠ 0 → χ a = c * normFinrank a
/-- 要求WittField等条件同时成立。 -/
def NumberFieldPrimesCond_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittField P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittField P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'
/-- 要求所需的τ存在。 -/
def NumberFieldPrimesCond_3 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittField P, Pair.rkBd ⟨P, τ⟩ = ψ
/-- 要求该结论。 -/
def SubCondCond_2 : Prop := NumberFieldPrimesCond_2 → NumberFieldPrimesCond_3 → NumberFieldPrimesCond
/-- 要求E.SubCond_3。 -/
def SubCondCond : Prop := NumberFieldBasisCond_5 fun E => E.SubCond_3
/-- 要求E.PrimesSubCond_9。 -/
def ArithAllDegreesFormCond_48 : Prop := NumberFieldNormFinrankCond_2 → SubCondCond → NumberFieldBasisCond_5 fun E =>
    E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S
/-- 要求E.PrimesSubCond_9。 -/
def ArithAllDegreesFormCond_43 : Prop := SubCondCond →
    (NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ S => E.B.StepGen S) →
  NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True
/-- 要求E.PairSubCond。 -/
def ArithAllDegreesFormCond_42 : Prop := NumberFieldPrimesCond_2 → (NumberFieldBasisCond_5 fun E => E.PrimesSubCond_9 fun _ _ _ => True) →
  NumberFieldBasisCond_5 fun {A} _ _ _ _ E => PrimesMatrixCond A → E.PairSubCond
/-- 要求E.PairSubCond_2。 -/
def ArithAllDegreesFormCond_38 : Prop := NumberFieldBasisCond_5 fun E => E.PairSubCond_2
/-- 要求E.PrimesMatrixCond_9。 -/
def ArithAllDegreesFormCond_49 : Prop := NumberFieldPrimesCond_2 → NumberFieldBasisCond_5 fun E => E.PrimesMatrixCond_9
/-- 汇集b、b_eq等数据。 -/
structure NumberFieldBasisFinrankActData_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : NumberFieldPrimesPlaceDegData A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.StepGen S → A.StepGen (st.e ι S)
  zEqW : ∀ U, st.e Unit (B.ext U) = SMS.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.localReal ℓ t S = A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)
end Arithmetic.AllDegreesForm
end
end

/- P.M17923 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace StableProdCongrApply
section wordAux_7
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEq_70 [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    arAct W (matZ R (matrixAux_109 n t)) y = fun p => arAct W (matZ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [arEqSum, arEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [matZ, matrixAux_109, Ne.symm hc]) (by simp)]
  simp [matZ, matrixAux_109]
/-- 分情形证明matrixAux_109恒等式。 -/
theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]
/-- 分情形证明matrixAux_109恒等式。 -/
theorem prodCongrEq (e : ι ≃ κ) : matrixAux_109 n (reindexMat ℤ e) = reindexMat ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, reindexMat, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end wordAux_7
section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}
/-- 分情形证明funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq_2 (t : Matrix κ ι ℤ) : funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply, matrixAux_109]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]
/-- 由mulLin2推出matZ恒等式。 -/
theorem sel2 (R : Type) [CommRing R] (f : κ → ι) : matZ R (selA ℤ f) = selA R f := mulLin2 (Int.castRingHom R) f
/-- 逐点验证matZ恒等式。 -/
theorem applyCastEq (R : Type) [CommRing R] (e : ι ≃ κ) : matZ R (reindexMat ℤ e) = reindexMat R e := by
  funext k i; simp [matZ, reindexMat, apply_ite (Int.cast : ℤ → R)]
/-- 改写后证明funcGtCardEq恒等式。 -/
theorem selEq_3 (f : κ → ι) : funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← sel2, matrixOfApplyEq_2, selAux, sel2]
end Regular
section Stable
variable {A : AGG} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FMS.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st
/-- 改写后证明st.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') =
      AGG.reindexSp (Equiv.sumProdDistrib ι κ n).symm (AGG.dirSp (st.e ι S) (st.e κ S')) := by
  have h : (S.directSum S' : N.Sub (ι ⊕ κ)) = S.comap (selA 𝔽 Sum.inl) ⊓ S'.comap (selA 𝔽 Sum.inr) :=
    SMS.Sub.aEqB fun x => by
      simp only [SMS.Sub.dirIffInl, SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7]; rfl
  rw [h, map_inf, st.comap, st.comap, selEq_3, selEq_3]
  refine SMS.Sub.aEqB fun x => ?_
  simp only [SMS.Sub.iffIff, SMS.Sub.sysActIff, arAct7, MatCalculus.iffSub, SMS.Sub.dirIffInl]
  rfl
end Stable
/-- 分情形证明A.globalDefect恒等式。 -/
theorem equivEq_11 {A : AGG} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.globalDefect (projLeftMat (ι × n) (κ × n)) (AGG.reindexSp (Equiv.sumProdDistrib ι κ n) X) = A.globalDefect (matrixAux_109 n (projLeftMat ι κ)) X := by
  have h : (matrixAux_109 n (projLeftMat ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      projLeftMat (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [matrixAux_109, projLeftMat, eq_comm]
    · simp [matrixAux_109, projLeftMat]
  rw [← h]
  exact WordComm.submatId10 _ _ _ _
section NumHt
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
/-- 化简后证明maxAbs恒等式。 -/
theorem leAntisymmSupLeEq_3 [Nonempty n] (g : Matrix κ ι ℤ) : maxAbs (matrixAux_109 n g) = maxAbs g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [matrixAux_109, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (matrixAux_109 n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [matrixAux_109]
omit [Fintype κ] in
/-- 化简后证明matrixAux_109恒等式。 -/
theorem mulVecEq_3 (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_109 n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matrixAux_109, ite_mul]
omit [Fintype κ] in
/-- 逐点验证Function.Injective。 -/
theorem injectiveMulVec_6 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_109 n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVecEq_3, ← mulVecEq_3, h]
  exact congrFun (hg h') i
/-- 分情形证明logCost恒等式。 -/
theorem cardEq_50 (g : Matrix κ ι ℤ) : logCost (matrixAux_109 n g) = Fintype.card n * logCost g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => matrixAux_109 n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i h
      simp_all [matrixAux_109]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [matrixAux_109]
    · intro i _
      rfl
  unfold logCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end NumHt
section LamInsertRangeParData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include parAux_2
/-- 逐点验证B.globalReal不等。 -/
theorem summRankNe (d : ArakDeg A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.StepGen S) : B.globalReal t S ≠ ∞ := by
  have h := d.summable (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) (parAux_2.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.globalReal (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (parAux_2.st.e ι S) = finrank ℚ 𝔽 * B.globalReal t S := by
    simp only [AGG.globalReal, ← parAux_2.tau, NumberFieldPrimesPlaceDegData.globalReal, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end LamInsertRangeParData
section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]
/-- 逐点定义matrixAux_597。 -/
def matrixAux_597 (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2
omit [Fintype ι] [DecidableEq n] in
/-- 改写后证明b.repr恒等式。 -/
theorem reprEq_3 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]
omit [Fintype ι] in
/-- 逐点验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing g) = matZ ℚ (matrixAux_597 ω g) := by
  funext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, matrixAux_597, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    reprEq_3 ω hb]
omit [NumberField 𝔽] in
/-- 改写后证明matrixAux_597恒等式。 -/
theorem matrixEqRepr_2 (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (matrixAux_597 ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hvAux : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hvAux] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, matrixAux_597]
omit [NumberField 𝔽] in
/-- 逐点验证Function.Injective。 -/
theorem injectiveMatrix_16 {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (matrixAux_597 ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← matrixEqRepr_2, ← matrixEqRepr_2, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral
section Bounds
/-- 借助单调性证明logCost的上界。 -/
theorem cardBd11 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold logCost
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_84 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ localHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 由discr推出logRootDiscriminant非负。 -/
theorem valueNonneg_48 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDiscriminant 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good
end Bounds
section Main
variable {A : AGG} (d : ArakDeg A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : NumberFieldPrimesPlaceDegData A 𝔽} (good : BasisFinrankHouseGramSchmidtData 𝔽 ω) (parAux_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B)
/-- 由finrank_pos推出维数的上界。 -/
theorem finrankStrictBound_4 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))
end Main
end StableProdCongrApply
end Arithmetic.AllDegreesForm
end
end

/- P.M60283 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明系数非零。 -/
private lemma WittField.coeffNeZero_2 (P : Nat.Primes) {x : WittField P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittField P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero
/-- 分情形证明属于Ideal.span。 -/
theorem WittField.idealIffCoeff (P : Nat.Primes) (x : WittField P) :
    x ∈ Ideal.span {((P : ℕ) : WittField P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (WittField.coeffNeZero_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittField P), mul_assoc]
      exact dvd_mul_right _ _
/-- 由coeffNeZero_2推出IsUnit的等价刻画。 -/
theorem WittField.isUnitIffCoeff (P : Nat.Primes) (x : WittField P) : IsUnit x ↔
    x.coeff 0 ≠ 0 :=
  ⟨WittField.coeffNeZero_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩
/-- 用反证法证明两项为零。 -/
theorem WittField.xEqZero_25 (P : Nat.Primes) (x : WittField P)
    (h : ∀ k : ℕ, ((P : ℕ) : WittField P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittField P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : WittField P) ∣ (b : WittField P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
omit [NumberField 𝔽] in
/-- 改写后证明不属于RingHom.ker。 -/
theorem ringHomNotMem (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.rkBd ⟨P, τ⟩) ^ 2 := by
  intro hP
  have hmapAux : (RingHom.ker (Pair.rkBd ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : WittField P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, WittField.idealIffCoeff]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : WittField P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmapAux 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : WittField P).coeff 0 = 0 :=
    (WittField.idealIffCoeff P _).mp (Ideal.mem_span_singleton_self _)
  have hNeA : ((P : ℕ) : WittField P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have honeA : ((P : ℕ) : WittField P) * w = 1 := by
    refine (mul_left_cancel₀ hNeA ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (WittField.isUnitIffCoeff P _).mp (IsUnit.of_mul_eq_one _ honeA) hz
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 由整数约束推出该结论。 -/
private theorem powDivisibility_23 {R : Type*} [CommRing R] (p k : ℕ) (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  have h1 : (p : R) ∣ x - y := (dvd_pow_self _ (by omega)).trans h
  have h2 := mul_dvd_mul h (dvd_geom_sum₂_self h1)
  rw [← geom_sum₂_mul, pow_succ, mul_comm _ (x - y)]
  exact h2
omit [NumberField 𝔽] in
/-- 改写后证明属于RingHom.ker。 -/
private theorem ringHomMembership_3 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) :
    ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  rw [RingHom.mem_ker, map_natCast]
  exact CharP.cast_eq_zero _ _
/-- 改写后证明所需的y存在。 -/
private theorem powMemRingHom (P : Nat.Primes) (τ : 𝓞 𝔽 →+* WittField P) (a : 𝓞 𝔽) :
    ∃ y, a - y ^ (P : ℕ) ∈ RingHom.ker (Pair.rkBd ⟨P, τ⟩) := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := ringHomMembership_3 P τ
  have hNeA : 𝔭 ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hP
    exact P.2.ne_zero (by exact_mod_cast hP)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := 𝔭.finiteQuotientOfFreeOfNeBot hNeA
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  obtain ⟨z, hz⟩ := surjective_frobenius (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) (Ideal.Quotient.mk 𝔭 a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, ← hz, frobenius_def]
/-- 用归纳法证明τ'恒等式。 -/
theorem ringHomKerEq (P : Nat.Primes) (τ τ' : 𝓞 𝔽 →+* WittField P)
    (h : ∀ a, (τ a).coeff 0 = (τ' a).coeff 0) :
    τ = τ' := by
  set 𝔭 := RingHom.ker (Pair.rkBd ⟨P, τ⟩)
  have hcoeff : ∀ x y : WittField P, (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := fun x y =>
    map_sub (WittVector.constantCoeff) x y
  have hmem : ∀ m, m ∈ 𝔭 ↔ (τ m).coeff 0 = 0 := fun m => Iff.rfl
  have hdvd : ∀ m ∈ 𝔭, ((P : ℕ) : WittField P) ∣ τ' m := fun m hm => by
    rw [← Ideal.mem_span_singleton, WittField.idealIffCoeff, ← h m]
    exact (hmem m).1 hm
  obtain ⟨s, hs, hsmCore⟩ : ∃ s ∉ 𝔭, ∀ m ∈ 𝔭, ∃ z, s * m = (P : ℕ) * z := by
    have hle : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).2 (ringHomMembership_3 P τ)
    obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.2 hle
    have hPair : ¬ J ≤ 𝔭 := fun hJpCore => ringHomNotMem P τ (by
      have h1 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := hJA ▸ Ideal.mem_span_singleton_self _
      rw [sq]
      exact Ideal.mul_mono_right hJpCore h1)
    obtain ⟨s, hsJCore, hs⟩ := Set.not_subset.1 hPair
    refine ⟨s, hs, fun m hm => ?_⟩
    have h1 : m * s ∈ Ideal.span {((P : ℕ) : 𝓞 𝔽)} := hJA ▸ Ideal.mul_mem_mul hm hsJCore
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨z, by rw [mul_comm s, ← hz, mul_comm]⟩
  have hunit : IsUnit (τ s) := (WittField.isUnitIffCoeff P _).2 fun h0 =>
      hs ((hmem s).2 h0)
  have key : ∀ k : ℕ, ∀ a, ((P : ℕ) : WittField P) ^ (k + 1) ∣ τ a - τ' a := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, WittField.idealIffCoeff, hcoeff, h,
        sub_self]
    | succ k ih =>
      have hm : ∀ m ∈ 𝔭, ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ τ m - τ' m := by
        intro m hm
        obtain ⟨z, hz⟩ := hsmCore m hm
        have h1 : ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ τ s * τ m - τ' s * τ' m := by
          rw [← map_mul, ← map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub,
            pow_succ' _ (k + 1)]
          exact mul_dvd_mul_left _ (ih z)
        have h2 : ((P : ℕ) : WittField P) ^ (k + 1 + 1) ∣ (τ s - τ' s) * τ' m := by
          rw [pow_succ]
          exact mul_dvd_mul (ih s) (hdvd m hm)
        have h3 : τ s * (τ m - τ' m) = (τ s * τ m - τ' s * τ' m) - (τ s - τ' s) * τ' m := by ring
        have h4 := dvd_sub h1 h2
        rw [← h3] at h4
        exact hunit.dvd_mul_left.1 h4
      intro a
      obtain ⟨y, hy⟩ := powMemRingHom P τ a
      have e : τ a - τ' a = (τ y ^ (P : ℕ) - τ' y ^ (P : ℕ)) +
          (τ (a - y ^ (P : ℕ)) - τ' (a - y ^ (P : ℕ))) := by
        simp only [map_sub, map_pow]
        ring
      rw [e]
      exact dvd_add (powDivisibility_23 _ _ (by omega) (ih y)) (hm _ hy)
  refine RingHom.ext fun a => sub_eq_zero.1 (WittField.xEqZero_25 P _ fun k => ?_)
  exact (pow_dvd_pow _ k.le_succ).trans (key k a)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由ringHomNotMem推出该结论。 -/
theorem arithAllDegreesForm_13 : NumberFieldPrimesCond_2 := fun _ _ _ P =>
  ⟨fun τ => ringHomNotMem P τ, fun τ τ' h => ringHomKerEq P τ τ' h⟩
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 分情形证明所需的J存在。 -/
theorem idealEqRingHom_2 (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P)
    (hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2) :
    ∃ (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽), Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J ∧ ¬ J ≤
        RingHom.ker ψ ∧ θ ∈ J ∧
      ψ θ ≠ 0 ∧ ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q) := by
  classical
  set 𝔭 := RingHom.ker ψ with hWeightedHomogeneousComponent
  have hMvPolyEq_4 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact CharP.cast_eq_zero (AlgClosZMod P) (P : ℕ)
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hNeA : 𝔭 ≠ ⊥ := fun h => hP0 (by rw [h] at hMvPolyEq_4; simpa using hMvPolyEq_4)
  obtain ⟨J, hJA⟩ : 𝔭 ∣ Ideal.span {((P : ℕ) : 𝓞 𝔽)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4)
  have hPair : ¬ J ≤ 𝔭 := by
    intro h
    apply hP
    have : Ideal.span {((P : ℕ) : 𝓞 𝔽)} ≤ 𝔭 ^ 2 := by
      rw [hJA, pow_two]; exact Ideal.mul_mono_right h
    exact this (Ideal.subset_span rfl)
  obtain ⟨j, hjJCore, hj⟩ := SetLike.not_le_iff_exists.mp hPair
  have hj0 : ψ j ≠ 0 := fun h => hj (RingHom.mem_ker.mpr h)
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭 hNeA
  have : Finite ψ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange ψ).toEquiv
  have hF : IsField ψ.range := Finite.isField_of_domain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ψ.range)ˣ)
  have hRangeNeSubtype : (⟨ψ j, j, rfl⟩ : ψ.range) ≠ 0 := fun h => hj0 (congrArg Subtype.val h)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hRangeNeSubtype
  obtain ⟨t, ht⟩ := RingHom.mem_range.mp ((g : ψ.range) * u).2
  have hgjAux : ψ (t * j) = (g : ψ.range) := by
    rw [map_mul, ht]
    have := congrArg Subtype.val hu
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rw [Subring.coe_mul, mul_assoc, mul_comm (u : AlgClosZMod P), this, mul_one]
  refine ⟨J, t * j, hJA, hPair, J.mul_mem_left t hjJCore, ?_, fun x => ?_⟩
  · rw [hgjAux]; exact fun h => g.ne_zero (Subtype.ext h)
  · by_cases hx : ψ x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxF : (⟨ψ x, x, rfl⟩ : ψ.range) ≠ 0 := fun h => hx (congrArg Subtype.val h)
      obtain ⟨v, hvAux⟩ := hF.mul_inv_cancel hxF
      obtain ⟨k, hk⟩ :=
        (mem_powers_iff_mem_zpowers).mpr (hg (Units.mkOfMulEqOne _ _ hvAux))
      refine ⟨X ^ k, ?_⟩
      have := congrArg (fun w : (ψ.range)ˣ => ((w : ψ.range) : AlgClosZMod P)) hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, Subring.coe_pow] at this
      simp [map_pow, hgjAux, this]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
open scoped TensorProduct
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明algebraMap恒等式。 -/
private lemma algebraMapEqN {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl
/-- 用外延性验证LinearMap.mul恒等式。 -/
private lemma linearMapEq_26 (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) :=
      e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]
/-- 用反证法证明LinearMap.mul等条件同时成立。 -/
theorem linearMapNeZero (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgClosZMod P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (hJA : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (hRingHomBound : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J)
    (hValueNeZero_46 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P))).derivative.eval
          (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with hWeightedHomogeneousComponent
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← hJA]
    exact Ideal.mem_span_singleton_self _
  have hIdealEq_26 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have hIsMaximalEqBy : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at hIdealEq_26
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact hRingHomBound ((hIsMaximalEqBy.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, hJA, Ideal.mul_eq_inf_of_coprime hsup]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [algebraMapEqN, algebraMapEqN, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have ht0Aux : t ≠ 0 := fun h => hValueNeZero_46 <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, hWeightedHomogeneousComponent, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [linearMapEq_26, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* AlgClosZMod P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (AlgClosZMod P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have hAddEqSubm : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have hmapAux : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (AlgClosZMod P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [hmapAux, hAddEqSubm]
  constructor
  · refine Polynomial.IsRoot.map φ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ ht0Aux)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明所需的b存在。 -/
theorem aevalEqCoeff_5 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : AlgClosZMod P)
    (hy : (f.map (Int.castRingHom (AlgClosZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (AlgClosZMod P))).derivative.eval y ≠ 0) :
    ∃ b : WittField P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : WittField P), ((h.map (Int.castRingHom (WittField P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (AlgClosZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (WittField P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (WittField P)))
      (Int.castRingHom (AlgClosZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (WittField P)[X] := f.map (Int.castRingHom (WittField P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := AlgClosZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : WittField P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : WittField P)})
      (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub
end Arithmetic.AllDegreesForm
end
end

/- P.M24180 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 取对数定义logFinrank_6。 -/
def logFinrank_6 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2
/-- 要求所需的w存在。 -/
def InfinitePlaceDiscrCond {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F
/-- 要求所需的x存在。 -/
def NumberFieldFractionalIdealCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), InfinitePlaceDiscrCond x ε I ∧ InfinitePlaceDiscrCond x ε I'
/-- 要求所需的b'存在。 -/
def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖
/-- 要求e.repr的上界。 -/
def ReprExpCond {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
/-- 要求所需的e存在。 -/
def NumberFieldBasisCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e
section Laws
variable {A : AGG} {F : Type} [Field F] [NumberField F]
/-- 汇集pow、hGrpOverEq_5等数据。 -/
structure BasisFinrankSubMixedEmbeddingData {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : NumberFieldPrimesPlaceDegData A F) extends NumberFieldBasisFinrankActData_2 (ω := ω) B where
  pow : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  hGrpOverEq_5 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.realize ℓ S) = A.realize ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (funcGtCardEq ω t)
namespace NumberFieldPrimesPlaceDegData
variable (B : NumberFieldPrimesPlaceDegData A F) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由B.pl构造relGrpOver_4。 -/
def relGrpOver_4 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.realize ℓ (S.map (mvPolyFractionRing t))) (B.op ℓ t (B.realize ℓ S))
/-- 要求B.op的上界。 -/
def MatrixCond_4 (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end NumberFieldPrimesPlaceDegData
/-- 汇集rel、hMulEq_2等数据。 -/
structure RelMatrixSubMixedEmbeddingData (B : NumberFieldPrimesPlaceDegData A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hMulEq_2 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.MatrixCond_4 ℓ n → B.grpPrimes ℓ (S.map (mvPolyFractionRing t) : B.M.Sub ι) n = B.grpPrimes ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.IsFinGenerated y → B.MatrixCond_4 ℓ ((B.pl ℓ).isUnitIffEval y)
/-- 要求B.relGrpOver_4等条件同时成立。 -/
def MatrixSubCond_2 {d : ArakDeg A} {B : NumberFieldPrimesPlaceDegData A F} (dg : NumberFieldDegSubDegData d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.StepGen S →
    0 ≤ c → (∀ k i, localHeight (t k i) ≤ c) → (∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (mvPolyFractionRing t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal ≤ FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws
/-- 要求所需的B存在。 -/
def NumberFieldCond_23 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F], PrimesMatrixCond A →
  ∃ (B : NumberFieldPrimesPlaceDegData A F) (dg : NumberFieldDegSubDegData d B), RelMatrixSubMixedEmbeddingData B ∧ MatrixSubCond_2 dg
/-- 要求该结论。 -/
def ClosedCondSubCondCond : Prop := NormedAddCommGroupInnerProduct_11 → NormedAddCommGroupInnerProduct_12 → NormedAddCommGroupInnerProduct_10 → MatrixCastCond_3 →
  NormedAddCommGroupInnerProduct_5
/-- 要求该结论。 -/
def NumberFieldBasisCond_6 : Prop := NumberFieldFractionalIdealCond_4 → NormedAddCommGroupInnerProduct_5 → NumberFieldBasisCond_7
/-- 要求所需的B存在。 -/
def NumberFieldBasisCond : Prop := ClosedCond_3 → ClosedSubgroupEquivCond → NumberFieldBasisCond_5 fun {A} {𝔽} _ _ {ω} E => E.SubCond_3 →
  (E.PrimesSubCond_9 fun _ _ _ => True) → E.PairSubCond → E.PairSubCond_2 → E.PrimesMatrixCond_9 →
  ∃ B : NumberFieldPrimesPlaceDegData A 𝔽, Nonempty (BasisFinrankSubMixedEmbeddingData (ω := ω) B)
/-- 要求该结论。 -/
def NumberFieldBasisCond_8 : Prop := ∀ (A : AGG) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), BasisFinrankSubMixedEmbeddingData (ω := ω) B → RelMatrixSubMixedEmbeddingData B
/-- 要求所需的dg存在。 -/
def NumberFieldBasisCond_3 : Prop := ∀ (A : AGG) (d : ArakDeg A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : NumberFieldPrimesPlaceDegData A F), ReprExpCond e → BasisFinrankSubMixedEmbeddingData (ω := ω) B → ∃ dg : NumberFieldDegSubDegData d B, MatrixSubCond_2 dg
/-- 改写后证明NumberFieldCond_23。 -/
theorem frobBasis (finsuppEqAdd : NumberFieldBasisCond_7) (power : ClosedCond_3) (act : ClosedSubgroupEquivCond) (midNumbers : BasisCond)
    (filterLoc : BasisCondNumberFieldCond) (char : NumberFieldNormFinrankCond_2) (prime : NumberFieldPrimesCond_2) (unifEqRoot : SubCondCond) (equivPerm : ArithAllDegreesFormCond_48)
    (mulBd : ArithAllDegreesFormCond_43) (pderivGt : ArithAllDegreesFormCond_42) (rw : ArithAllDegreesFormCond_38) (sm2 : ArithAllDegreesFormCond_49) (powers : NumberFieldBasisCond)
    (mixedEmbeddingAux : NumberFieldBasisCond_8) (degree : NumberFieldBasisCond_3) : NumberFieldCond_23 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := filterLoc midNumbers A.toGsGeo F ω
  have index := mulBd unifEqRoot (equivPerm char unifEqRoot)
  obtain ⟨B, ⟨parAux_2⟩⟩ := powers power act A F ω E (unifEqRoot A F ω E) (index A F ω E) (pderivGt prime index A F ω E frob)
    (rw A F ω E) (sm2 prime A F ω E)
  obtain ⟨e, he⟩ := finsuppEqAdd F
  obtain ⟨dg, torsionPoints⟩ := degree A d F ω e B he parAux_2
  exact ⟨B, dg, mixedEmbeddingAux A F ω B parAux_2, torsionPoints⟩
end Arithmetic.AllDegreesForm
end
end
