import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc2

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

/- P.M35069 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond.AlgA (depAevalEq_2)
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明属于smDep。 -/
private theorem wittVectorMemSubmDep (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ smDep p (arithAux_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalId p (arithAux_2 r m) K l).coeff 0 ∈ smDep p (arithAux_2 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.aevalEqMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4).coeff 0 ∈ smDep p (arithAux_2 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mulDep (Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodA := Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond_9.prodMemDep_3 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodA
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depBound ?_
    (mulDep (Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depMembership_5 (g₀.coeff 0)) hprodA)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmAux.le
/-- 由线性关系推出该结论。 -/
theorem wittVectorCoeff (hP : PrimeWittVectorCond_14) (hH : PrimeMvPolyCond_4) : PrimeWittVectorCond_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hMvPolyEqZero_2 hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeEq_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
    ![WittVector.teichmuller p c * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) +
          Y * w] with hx
  set e : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
      ![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] with he
  have evalEqNatDegree : c ^ N₀ * ev K _ (aevalEq_29 p K r m) P = ev K _ (x + e) P := by
    rw [← depAevalEq_2 p K (depA 2 (m + 1)) _ (aevalEq_29 p K r m) c N₀ P hMvPolyEqZero_2]
    refine congrArg (fun f => f P) (evalId5L (K := K) (dep := depA 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * aevalEq_29 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, aevalEq_29, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, aevalEq_29, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depA 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpowA : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hAddBound_17 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic.HomogSquarefreeCond.AlgA.PrimeWittVectorCond_3.pMemSubmDep_3 hMvPolyEqZero_2 hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeEq_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ smDep p (arithAux_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powDep (powDep (wittVectorMemSubmDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic.HomogSquarefreeCond.AlgA.PrimeDepCond.depBound ?_ h1
    have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmAux]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := Arithmetic.HomogSquarefreeCond.AlgA.PrimeWittVectorCond_3.mulMemDep_2 hFinrankIntermediateField hAddBound_17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowA, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace PrimeWittVectorCond_14
/-- 整理多项式得乘积恒等式。 -/
theorem prodEqWittVector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ v) * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) *
        wittVector_14 p K r m g₀ θ v := by
  simp only [wittVector_16, wittVector_14, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, aevalEq_29,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring
end PrimeWittVectorCond_14
/-- 整理多项式得该结论。 -/
theorem mulAssocMapAdd : PrimeWittVectorCond_14 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PrimeWittVectorCond_14.prodEqWittVector, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (psIdl K (arithAux_2 r m))) = t
  generalize aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring = b
  generalize aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond.AlgA (supportFilter)
open Arithmetic.HomogSquarefreeCond.AlgA.PrimeMvPolyCond_4 (ElimInrCarrier supportSup_2 elimAux_53 wittVectorMvPoly wittVectorMvPoly_2 mvPolyAux_244 finsuppEquivFunOnFinite_3
  mvPolyAux_255
  weightEqPowP79 finsuppEq_29 depBound prodMemSubmDep_6 depMemDep)
namespace PrimeMvPolyCond_4
section formallySmoothIsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}
variable (p K m) in
/-- 逐点定义该量。 -/
def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (psIdl K (arithAux_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] psIdl K (arithAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)
/-- 改写后证明和式恒等式。 -/
theorem wittVectorEq_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (formallySmoothIsLocalRing p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* psIdl K (arithAux_2 r m))
            (mvPolyAux_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
            Pt p (Fin 2) (psIdl K (arithAux_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolyAux_244]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * wittVectorMvPoly p K m j₀ * wittVectorMvPoly_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WVD.wittIffCoeff.2 fun j
        hj => ?_
    · simp [formallySmoothIsLocalRing]
    · simp only [wittVectorMvPoly, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPoly_2, formallySmoothIsLocalRing, hj]
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEqMonomial (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] :
        Pt p (Fin 2) (psIdl K (arithAux_2 r m)))
        (monomial I 1) =
      formallySmoothIsLocalRing p K m r ρ w (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)) := by
  rw [sfE, evalId5L (fun l => (wittVectorEq_54 l).symm)]
/-- 改写后证明monomial恒等式。 -/
theorem monomialEq_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]
/-- 整理多项式得属于smDep。 -/
theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      smDep p (arithAux_2 r m) K 1 (Γ * ((Finsupp.weight (elimAux_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmDep_6 Finset.univ _ _ fun j _ => powDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimAux_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end formallySmoothIsLocalRing
section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (psIdl K (arithAux_2 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}
/-- 改写后证明属于submAux_76。 -/
theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ idlEqP p 1 (finsuppEquivFunOnFinite_3 d))
    (hk : idlEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ)
        (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submAux_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk
/-- 由多项式不等式推出属于submAux_76。 -/
theorem wittMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ smDep p (arithAux_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : ProjH (depA 2 (m + 1)))
    (h1 : 1 ≤ idlEqP p 1 I) (hID : idlEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : psIdl K (arithAux_2 r m)}
    (hQ : Q ∈ smDep p (arithAux_2 r m) K 1 (Λ * (D' - idlEqP p 1 I))) :
    Q * ev K (depA 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalEq p K r m ρ j₀ * w] : Pt p (Fin 2) (psIdl K (arithAux_2 r m)))
            (monomial I 1) ∈
      submAux_76 p K r m k ρ * smDep p (arithAux_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolyAux_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolyAux_255 (K := K) (w := elimAux_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonomial, (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegAux : idlEqP p 1 (finsuppEquivFunOnFinite_3 d) = idlEqP p 1 I := by rw [finsuppEq_29, weightEqPowP79 hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPowP79 hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialEq_7, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalEq p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (monomialMembership (hdegAux ▸ h1) (hdegAux ▸ hID.trans hD'))
    (depBound ?_ (mulDep hWittVector_5 hQ)))
  nlinarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]
end sumNeClosedBall
end PrimeMvPolyCond_4
open PrimeMvPolyCond_4 in
/-- 分情形证明PrimeMvPolyCond_4。 -/
theorem wittVector_29 : PrimeMvPolyCond_4 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [eval10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => idlEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ idlEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : idlEqP p 1 I ≤ D'
  · exact wittMemAdd hΛ hΓ hw I h1 hID hD'
      (depMemDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMem I hP))
  · have hzeroA : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : idlEqP p 1 a ≤ D' - idlEqP p 1 I := depMem I hP ha
      rw [not_le] at hID
      linarith [degNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroA, map_zero, zero_mul]
    exact zero_mem _
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_85)
open Arithmetic.HomogSquarefreeCond.AlgA (supportFilter residualPow depAux_2)
/-- 由多项式不等式推出该结论。 -/
theorem keySupport (hF : PrimeWittVectorCond_11) : PrimeWittVectorCond_6 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
      ∃ R : psIdl K (arithAux_2 r m), ev K (depA 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U] (D p K I P) =
            grpOver_2 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ idlEqP p 1 I := degNonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    (if hI : I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter
        (fun I => idlEqP p 1 I < 1) then R I hI else 0) *
      ev K (depA 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (finrankEqDep submAux_85)
namespace PrimeWittVectorCond_11
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 用外延性验证维数恒等式。 -/
theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : IhCases r)
    (L U : WittVector p (psIdl K (arithAux_2 r m)))
    (Q : psIdl K (depA 2 (m + 1))) :
    ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U]
        (ev K (depA 2 (m + 1)) (finrankEqDep p K m θ e) Q) =
      ev K (depA 2 (m + 1)) ![L, WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U] Q := by
  set φ := ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
      (aevalId p (depA 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, aevalId p (arithAux_2 r m) K y, U] l) :=
    fun l => wittVecE2 (dep := depA 3 (m + 1)) _ l
  have hC : WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  fin_cases l
  · exact h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalId p (arithAux_2 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (aevalId p (depA 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : psIdl K (depA 3 (m + 1)) →+* psIdl K (arithAux_2 r m))
        (WittVector.map C θ * aevalId p (depA 3 (m + 1)) K 0 +
          aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalId p (arithAux_2 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]
/-- 分情形证明grpOver_2。 -/
theorem powDvdAdd_3 (y : IhCases r) (L U : WittVector p (psIdl K (arithAux_2 r m))) {N : ℕ} {s : ℝ}
    {Q : psIdl K (depA 3 (m + 1))} (hQ : Q ∈ sm101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver_2 p K r m y ^ N ∣ ev K (depA 3 (m + 1)) ![L, aevalId p (arithAux_2 r m) K y, U] Q := by
  have hb : grpOver_2 p K r m y ^ N = (aevalId p (arithAux_2 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver_2, grpOver, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (succPos m) := by
    have h : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (succPos m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, aevalId p (arithAux_2 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)
end PrimeWittVectorCond_11
/-- 改写后证明该结论。 -/
theorem submSubm_5 : PrimeWittVectorCond_11 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (finrankEqDep p K m θ e) (D p K I P) ∈ sm101 p K m (g - (e + m + 1) * idlEqP p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := PrimeWittVectorCond_11.powDvdAdd_3 y L U hQ hN
  exact ⟨R, by rw [← PrimeWittVectorCond_11.addEqWittVector, hR]⟩
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
namespace PrimeInjectiveCond
/-- 改写后证明monomial的等价刻画。 -/
theorem monomialIffSupport {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)
/-- 取elimInr_30为⟨(y, 0), Nat.succ_pos m⟩。 -/
def elimInr_30 (r m : ℕ) (y : IhCases r) : inrE (arithAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
/-- 化简后证明grpOver_2恒等式。 -/
theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (elimInr_30 r m y) ^ p ^ m := by
  simp only [grpOver_2, grpOver, aeval_X, aevalId, WittVector.coeff_mk, elimInr_30, arithAux_2, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]
end PrimeInjectiveCond
open PrimeInjectiveCond in
/-- 分情形证明PrimeInjectiveCond。 -/
theorem injectiveElimInr : PrimeInjectiveCond := by
  intro p _ K _ r m n y N Q hy hQ
  have hvAux : Function.Injective fun j => elimInr_30 r m (y j) := fun i j h =>
    hy (congrArg (fun v : inrE (arithAux_2 r m) => v.1.1) h)
  have hpowA : ∀ j, grpOver_2 p K r m (y j) ^ N j =
      monomial (Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]
  have hprodA : (∏ j, grpOver_2 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hpowA, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hprodA, monomialIffSupport]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, elimInr_30 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hvAux h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hpowA, monomialIffSupport] at hj
    simpa using hj a ha (elimInr_30 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M15284 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submAux_143 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux)
open Arithmetic.HomogSquarefreeCond.AlgA (depAux_2 cardAux_10 residualPow)
open Arithmetic.HomogSquarefreeCond.AlgA.PrimeCondCond_6 (qMemDep2 algebraMapMemSubmDep submDepBound_2 xMemSubmDep
  mulMemDep_2
  sumMemRange_2 powBoundAux_317)
namespace PrimeCharPCond_44
section IntermediateFieldAlgebraicCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由整数约束推出所需的A存在。 -/
theorem powEqSubmDep {u v : psIdl K dep} {c : ℝ} (hu : u ∈ smDep p dep K 1 c) (hvAux : v ∈ smDep p dep K 1 c)
    (g G : ℕ) :
    ∃ A B : psIdl K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ smDep p dep K 1 (G * c) ∧
      B ∈ smDep p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i),
      (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)),
        ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2Core⟩ := Finset.mem_filter.1 hi
      have hOneBound_48 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep2 (le_of_eq ?_)
      (mulDep (powDep hu (i - g)) (powDep hvAux (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep2 (le_of_eq ?_)
      (mulDep (powDep hu i) (powDep hvAux (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]
/-- 由线性关系推出属于Submodule.span。 -/
theorem submMembership_54 {N : Submodule K (psIdl K dep)} {a z b ρ φ ψ Pt E : psIdl K dep} {s : K}
    (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ smDep p dep K 1 1) (hz : z ∈ smDep p dep K 1 1) (hb : b ∈ smDep p dep K 1 1)
    (hρ : ρ ∈ smDep p dep K 1 1) (hφ : φ ∈ smDep p dep K 1 1) (hψ : ψ ∈ smDep p dep K 1 Ψ)
    (hEvalGtElim : Pt ∈ smDep p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (psIdl K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * smDep p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * smDep p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      smDep p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (psIdl K dep) s with hxs
  have hMulEq_78 : (0 : ℝ) ≤ K' * G := by positivity
  have hAddEq_71 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ smDep p dep K 1 2 := by
    have := mulDep hz hb
    norm_num at this
    exact this
  have hvAux : ρ * φ ∈ smDep p dep K 1 2 := by
    have := mulDep hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := powEqSubmDep hu hvAux g G
  have hG1Core := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have hG2Core := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * Pt = (z * b + ρ * φ - x) * -(S₁ * Pt) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * (z ^ g * A)) + e *
          (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G *
          (d * (z ^ g * A) + ρ ^ G * (B * Pt)) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1Core - (d * (z ^ g * A)) * hG2Core + Pt * hAB
  have hMvPolyEq_25 : Pt = (s ^ (g + G))⁻¹ • (x ^ (g + G) * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ smDep p dep K 1 2 := qMemDep2 (by norm_num) (algebraMapMemSubmDep 1 s)
  have hw : z * b + ρ * φ ∈ smDep p dep K 1 2 := add_mem hu hvAux
  have hzACore : z ^ g * A ∈ smDep p dep K 1 (g + G * 2) := by simpa using mulDep (powDep hz g) hA
  have haK : a ^ (K' * G) ∈ smDep p dep K 1 (K' * G) := by simpa using powDep ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hSubmDepEqBy_3 : a ^ K' * ψ ∈ smDep p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ smDep p dep K 1 K' := by simpa using powDep ha K'
    exact qMemDep2 (by linarith) (mulDep h1 hψ)
  have hφ' : φ ∈ smDep p dep K 1 (K' + Ψ + 1) :=
      qMemDep2 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have hBBound_9 : ρ ^ G * (B * Pt) ∈ smDep p dep K 1 (G * 1 + (g * 2 + c)) :=
      mulDep (powDep hρ G) (mulDep hB hEvalGtElim)
  rw [hMvPolyEq_25, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine xMemSubmDep _ _ (Submodule.mul_mem_mul hzb (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 (by norm_num) hx0 hw (g + G)) hEvalGtElim))))
    push_cast
    linarith
  · exact xMemSubmDep _ _ (neg_mem (submDepBound_2 _ (by linarith) (mulMemDep_2 _ hx hzACore)))
  · exact xMemSubmDep _ _ (submDepBound_2 _ (by linarith) (mulMemDep_2 _ he (mulDep haK hzACore)))
  · refine xMemSubmDep _ _ (Submodule.mul_mem_mul hφψ (qMemDep2 ?_ (neg_mem (mulDep
      (sumMemRange_2 hC hSubmDepEqBy_3 hφ' G) (mulDep hd hzACore)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (qMemDep2 (by linarith) (mulDep hd hzACore)) (qMemDep2 (by linarith) hBBound_9))
end IntermediateFieldAlgebraicCond_2
section RedData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
theorem grpOverEq_18 (h : MvPolynomial (Fin 2) K) :
    ev K _ (aevalEq_29 p K r m) (grpOver p (depA 2 (m + 1)) K h) =
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
  have e : (ev K _ (aevalEq_29 p K r m)).comp (grpOver p (depA 2 (m + 1)) K) =
      (grpOver p (arithAux_2 r m) K).comp (aeval
          ![(X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring]) := by
    have hu : ∀ l : Fin 2, (aevalId p (depA 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ :=
        fun l => by
      simp only [aevalId, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, grpOver, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h
/-- 清分母后证明属于smDep。 -/
theorem coeffMemSubmDep_11 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalEq_29 p K r m i).coeff j ∈ smDep p (arithAux_2 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hvAux : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (aevalEq_29 p K r m i).coeff j =
      X (⟨(![IhCases.polynomialMvPoly_4, IhCases.valuationEqSubring] i, j), hvAux⟩ : inrE (arithAux_2 r m)) := by
    fin_cases i <;> simp [aevalEq_29, aevalId, hj] <;> rfl
  rw [e]
  refine depIffSupp.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show idlEqP p 1 (Finsupp.single _ 1) ≤ _
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, one_smul, arithAux_2, pow_succ]
  field_simp
  rfl
/-- 化简后证明属于smDep。 -/
theorem submDepMembership_11 {γ : ℝ} {Q : psIdl K (depA 2 (m + 1))} (hQ : Q ∈ smDep p _ K 1 γ) :
    ev K _ (aevalEq_29 p K r m) Q ∈ smDep p (arithAux_2 r m) K 1 γ := by
  simpa using Arithmetic.HomogSquarefreeCond.AlgA.depAsSum p K (arithAux_2 r m) m 1 2
      (aevalEq_29 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => coeffMemSubmDep_11 i hj) hQ
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_9 (y : IhCases r) : grpOver_2 p K r m y ∈ smDep p (arithAux_2 r m) K 1 1 := by
  have h := Arithmetic.HomogSquarefreeCond.AlgA.CardPrimeCond_6.grpOverMemSubmDep_3 (p := p) (dep := arithAux_2 r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (IhCases r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h
/-- 由整数约束推出属于smDep。 -/
theorem grpOverMemSubmDep_12 :
    grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ∈ smDep p (arithAux_2 r m) K 1
            (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine Arithmetic.HomogSquarefreeCond.AlgA.CardPrimeCond_6.grpOverMemSubmDep_3 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (IhCases.zRange j) ^ (APF.PPM.RadicalEqProdPrimeFactorsRadical.ex r j - 1) :
      MvPolynomial (IhCases r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold APF.PPM.RadicalEqProdPrimeFactorsRadical.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp
end RedData
section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_20 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 2)) =
      grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
          grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead -
        algebraMap K _ (residualPow p K m s₀) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2]
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_22 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 3)) =
      grpOver_2 p K r m IhCases.lead - grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ K' * grpOver p (arithAux_2 r m) K
          (mvPolyAux_93 K r) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, mvPolyAux_93]
end Relations
end PrimeCharPCond_44
open PrimeCharPCond_44 in
/-- 用反证法证明PrimeCharPCond_44。 -/
theorem submLinearIndependent : PrimeCharPCond_44 := by
  intro hIso mulPos_21 mulPos_20 arithAllDegreesForm q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h
      δ _ hδ hO
  classical
  set I := submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)
  set liA := cardAux_10 q r s l m κ
  set w := depAux_2 p (depA 2 (m + 1))
  have hcap := powBoundAux_317 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hLinearIndependent : (liA : ℝ) + 2 * (submAux_99 r s l m : ℕ) + 2 * (submAux_77 s l m : ℕ) +
      (submMaxBeta_2 q m : ℕ) * (submAux_77 s l m : ℕ) +
      (submAux_77 s l m : ℕ) * ((submMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤
          4 * liA := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (submAux_77 s l m : ℝ) ≤ (submAux_77 s l m : ℕ) *
        ((submMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (submMaxBeta_2 q m),
              Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (submAux_99 r s l m),
      Nat.cast_nonneg (α := ℝ) (submMaxBeta_2 q m * submAux_77 s l m)]
  have hk1Aux : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cardAux submMaxBeta_2
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
      grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead - algebraMap K _
          (residualPow p K m s₀) ∈ I := by
    rw [← grpOverEq_20 (submMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithAllDegreesForm p K r m k _ 2 hk1Aux
  have hφψ : grpOver_2 p K r m IhCases.lead -
      grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta_2 q m * grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ∈ I := by
    rw [← grpOverEq_22 (submMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithAllDegreesForm p K r m k _ 3 hk1Aux
  have hs : residualPow p K m s₀ ≠ 0 := (hs₀.map (residualPow p K m)).ne_zero
  have hRoot := wittVectorCoeff mulAssocMapAdd wittVector_29
  have finrankLog_3 := keySupport submSubm_5
  have nonnegativeLeMax : ∀ P' : psIdl K (depA 2 (m + 1)),
      P' ∈ submAux_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : psIdl K (arithAux_2 r m),
        grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P' -
            grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt ∈ I * smDep p (arithAux_2 r m) K 1
                (liA : ℝ) ∧
          Pt ∈ smDep p (arithAux_2 r m) K 1 (2 * liA : ℝ) ∧
          (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ smDep p (arithAux_2 r m) K τ
              ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ
                  IhCases.beta)) ∧
          Pt ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submAux_77 s l m} ⊔ I) *
            smDep p (arithAux_2 r m) K 1 (4 * liA : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hEvalGtElim, hτ⟩ := mulPos_21 Arithmetic.HomogSquarefreeCond.AlgA.depArith
        Arithmetic.HomogSquarefreeCond.AlgA.depLam hRoot finrankLog_3
      Arithmetic.HomogSquarefreeCond.AlgA.depSubm primeCond_2 Arithmetic.HomogSquarefreeCond.mvPolyAevalEq_2 q s l m κ r k
          hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := mulPos_20 Arithmetic.HomogSquarefreeCond.AlgA.depArith Arithmetic.HomogSquarefreeCond.AlgA.depLam hRoot finrankLog_3
        injectiveElimInr
      Arithmetic.HomogSquarefreeCond.mvPolyAevalEq_2 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM
          P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ liA := Nat.cast_nonneg _
    refine ⟨Pt, hx, qMemDep2 (by linarith) hEvalGtElim, hτ, ?_⟩
    exact submDepBound_2 _ (by linarith) (submMembership_54 (K' := submMaxBeta_2 q m)
        (G := submAux_77 s l m)
      (g := submAux_99 r s l m) hs (Nat.cast_nonneg _) (grpOverMemSubmDep_9 _) (grpOverMemSubmDep_9 _) (grpOverMemSubmDep_9 _)
          (grpOverMemSubmDep_9 _)
      (grpOverMemSubmDep_9 _) grpOverMemSubmDep_12 hEvalGtElim hzb hφψ hx hE)
  obtain ⟨n, f, univEqMemSpan, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA absoluteValueAux_13 using fun i => (univEqMemSpan i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have err14 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => hNS ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose Pt hEvalGtElim using fun x : Fin n × S => nonnegativeLeMax _ (hIso _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → psIdl K (arithAux_2 r m) :=
      fun x => f x.1 • ev K _ (aevalEq_29 p K r m) (A x.1) with starProjectionAux_2
  have hA' : ∀ x, A' x ∈ smDep p (arithAux_2 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (submDepMembership_11 (qMemDep2 (Nat.cast_le.2 hδ) (hA x.1)))
  have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        ev K _ (aevalEq_29 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← grpOverEq_18, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, absoluteValueAux_13 i, map_mul]
    conv_lhs => rw [← err14 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [starProjectionAux_2, Algebra.smul_def]
    ring
  have hdiff : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
      grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) -
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt x * A' x ∈
        I * smDep p (arithAux_2 r m) K 1 (2 * liA : ℝ) := by
    rw [hEq34, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submDepBound_2 _ (by linarith) (mulMemDep_2 _ (hEvalGtElim x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => Pt (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hEvalGtElim (e j)).2.1, (hEvalGtElim (e j)).2.2.1, (hEvalGtElim (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => grpOver_2 p K r m IhCases.beta ^ submAux_99 r s l m * Pt x * A' x)
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end
