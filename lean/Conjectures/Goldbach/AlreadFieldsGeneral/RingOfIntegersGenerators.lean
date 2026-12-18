import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants
import Conjectures.Goldbach.AlreadFieldsGeneral.CAT0Ultralimits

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

/- P.M29007 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement
/-- 相对形式以扩张次数 r 为参数，余项仅涉及基域的对数根判别式与绝对次数。 -/
def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)
/-- 以同一底层指数构造三层和两层幂塔，分别控制相对误差的系数和次数对数的幂。 -/
def RelativeTowerBound : Prop := ∀ r n : ℕ, RelativeAt r n (tower 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (tower 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
end Arithmetic.RelativeForm
end

/- P.M66801 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
section
namespace AbcStatement
/-- 对任意次数和精度，同时要求根基与对数根判别式的系数为一加精度的倒数增量。 -/
def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAtCore d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
end AbcStatement
end
end

/- P.M79240 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.RelativeForm
open NumberField
/-- 以有理数域为基域。其判别式与次数都为一，故相对误差的括号恰好化为一。 -/
theorem sharpInequalityOfRelative (h : RelativeTowerBound) : AbcStatement.SharpInequalityAllDegrees :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, AbcStatement.tower] using this
end Arithmetic.RelativeForm
end

/- P.M43222 -/
/- 结合小生成元与剩余几何提升，传递高度估计。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
section PairComm
variable (F : Type) [Field F] [NumberField F]
/-- 取indicator2为Nat.clog 2 (finrank ℚ F) + 2。 -/
def indicator2 : ℕ := Nat.clog 2 (finrank ℚ F) + 2
/-- 取对数定义logAux_4。 -/
def logAux_4 : ℝ := Real.log (3 * finrankExp F) + logRootDiscriminant F
end PairComm
/-- 以求和定义valueAux。 -/
def valueAux {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (c : Finset (Fin r) → ℤ) : R :=
  ∑ J, (c J : R) * phaseAux s ∅ J
/-- 汇集lift、opTgt等数据。 -/
structure NumberFieldLiftValueHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (Λ : ℝ) :
    Prop where
  lift : ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp Λ * (1 + house (x : F))
  opTgt : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ, ∑ J,
      (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) →
    ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ
/-- 要求所需的r存在。 -/
def NumberFieldIndicatorEq_3 : Prop := ∀ (F : Type) [Field F] [NumberField F],
    ∃ (r : ℕ) (s : Fin r → 𝓞 F), r ≤ 7 * indicator2 F ∧
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F)) ∧
  NumberFieldLiftValueHouseData s (10 ^ 5 * indicator2 F ^ 2 * logAux_4 F)
/-- 以求和定义phaseAux_6。 -/
def phaseAux_6 {R : Type} [CommRing R] {r m : ℕ} (s : Fin r → R)
    (g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) R) (I : CardCarrier_2 m r)
    (c : Finset (Fin r) → ℤ) : R := ∑ I', g I I' * ∑ J, (c J : R) * phaseAux s I'.1 J
/-- 要求指数的上界。 -/
def ExpCard {r : ℕ} (ℓ : ℝ) (c : Finset (Fin r) → ℤ) (B : ℝ) : Prop :=
  ∀ J, |(c J : ℝ)| * Real.exp (ℓ * J.card) ≤ B
/-- 汇集g、unit等数据。 -/
structure NumberFieldMatrixUnitHouseData {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) (m : ℕ)
    (ℓ H E : ℝ) where
  g : Matrix (CardCarrier_2 m r) (CardCarrier_2 m r) (𝓞 F)
  unit : IsUnit g.det
  adapted : ∀ I I', g I I' ≠ 0 → I'.1.card ≤ I.1.card
  rank : CardCarrier_2 m r → ℕ
  rank_inj : Function.Injective rank
  step : CardCarrier_2 m r → 𝓞 F
  finsuppDistinct : ∀ I, step I ≠ 0 ∧ house ((step I : 𝓞 F) : F) ≤ Real.exp H
  wt : CardCarrier_2 m r → ℝ
  eNNRealLeMul : ∀ I, |wt I| ≤ H
  shift : ∀ I (N : ℤ), ∃ c, valueAux s c = 0 ∧ phaseAux_6 s g I c = N * step I ∧
      (∀ I', rank I < rank I' → phaseAux_6 s g I' c = 0) ∧
    ExpCard ℓ c (|(N : ℝ)| * Real.exp (wt I) + Real.exp H)
  total : ∑ I, ((m : ℝ) - I.1.card) * (wt I - ℓ * I.1.card) ≤ E
/-- 汇集r、r_le等数据。 -/
structure NumberFieldRLeIndicatorEqData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H T : ℝ) where
  r : ℕ
  r_le : r ≤ 40 * n * indicator2 F
  s : Fin r → 𝓞 F
  ℓ : ℝ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  weight : 0 ≤ ℓ ∧ ℓ * r ≤ H
  off : ∀ i (v : ℤ), |v| ≤ K → s i ≠ v
  lift : ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ExpCard ℓ c (Real.exp T * house (x : F) + Real.exp H)
  flag : ∀ m, m ≤ n → NumberFieldMatrixUnitHouseData s m ℓ H (n ^ 5 * logAux_4 F + T)
/-- 取对数定义indicatorEqLog。 -/
def indicatorEqLog (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  10 ^ 12 * n ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1))
/-- 用幂运算定义indicatorEq_3。 -/
def indicatorEq_3 (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := (100 * n * indicator2 F) ^ (n + 3)
/-- 要求Nonempty。 -/
def NumberFieldIndicatorEq : Prop := ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n →
  Nonempty (NumberFieldRLeIndicatorEqData F n K (indicatorEqLog F n K) (indicatorEq_3 F n))
end Arithmetic.AllDegreesForm
end
end

/- P.M97681 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section Defs
variable {F : Type} [Field F] [NumberField F]
/-- 要求所需的m存在。 -/
def TraceHouseCond {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
/-- 要求所需的g存在。 -/
def HouseFinrankCond {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, TraceHouseCond b g ∧ house (x - g) ≤ ε
/-- 要求house等条件同时成立。 -/
def HouseFinrankCond_2 (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
/-- 要求所需的y存在。 -/
def IdealLogCond (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
/-- 逐点定义mvPolyAux_25。 -/
def mvPolyAux_25 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
/-- 要求系数恒等式。 -/
def DegreeCoeffCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
/-- 要求指数的上界。 -/
def DegreeHouseCond {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
/-- 要求P.degreeOf等条件同时成立。 -/
def DegreeOfCoeffCond {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
/-- 汇集matrixCard、normLeHeight等数据。 -/
structure EqnMonicCond {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  matrixCard : NumberFieldLiftValueHouseData s Λ
  normLeHeight : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logAux_4 F + Real.log (expLog F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      HouseFinrankCond_2 (fun i => valueAux s (c i)) G ∧
    ∀ i, ExpCard ℓ (c i) (2 * G)
end Defs
/-- 要求所需的s存在。 -/
def NumberFieldIndicatorEq_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤ g →
  ∃ (s : Fin (indicator2 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    HouseFinrankCond_2 (fun i => valueAux s (c i)) ((2 * g) ^ indicator2 F * g) ∧
    ∀ i, ExpCard (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ indicator2 F * g))
/-- 要求所需的s存在。 -/
def NumberFieldFinrankCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  HouseFinrankCond_2 b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logAux_4 F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, TraceHouseCond b g → HouseFinrankCond b ((s : F) * g) ε → IdealLogCond g (Real.exp (7 * D)) ε D
/-- 要求所需的a存在。 -/
def NumberFieldLogCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logAux_4 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IdealLogCond (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
/-- 要求所需的t存在。 -/
def NumberFieldHouseCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * indicator2 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExp F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - valueAux t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ indicator2 F * (Real.exp A + 2)
/-- 要求所需的t存在。 -/
def NumberFieldFinrankCond_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → HouseFinrankCond_2 b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logAux_4 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (indicator2 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (indicator2 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        valueAux t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * indicator2 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * indicator2 F * A) * (1 + house ((a * x : 𝓞 F) : F))
/-- 要求所需的k存在。 -/
def MatrixMulVecCond : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_26 : Prop := NumberFieldIndicatorEq_2 → NumberFieldFinrankCond_59 → NumberFieldLogCond_2 → NumberFieldHouseCond_2 →
    NumberFieldFinrankCond_50 →
  MatrixMulVecCond → NumberFieldIndicatorEq_3
/-- 由RingHom.ker构造evalEqZero_4。 -/
def evalEqZero_4 {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
/-- 要求DegreeOfCoeffCond等条件同时成立。 -/
def NumberFieldHouseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, DegreeOfCoeffCond ℓ k P B → DegreeHouseCond ℓ m (mvPolyAux_25 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', DegreeOfCoeffCond (r := r) ℓ k P B → DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, ExpCard ℓ c B → ∃ P, DegreeOfCoeffCond ℓ 1 P B ∧ aeval s P = valueAux s c
/-- 要求s'。 -/
def NumberFieldExpCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), NumberFieldLiftValueHouseData s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      NumberFieldLiftValueHouseData s' (10 * Λ + 5)
/-- 要求所需的c存在。 -/
def NumberFieldValueCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    EqnMonicCond s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, valueAux s c = x ∧ ExpCard ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
/-- 要求所需的κ存在。 -/
def NumberFieldMvPolyCond_47 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  EqnMonicCond s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      evalEqZero_4 s ∧
    ∀ j, DegreeOfCoeffCond ℓ 2 (κ j) (Real.exp (8 * Λ))
/-- 要求所需的P存在。 -/
def NumberFieldDifferentIdealCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  EqnMonicCond s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      DegreeOfCoeffCond ℓ 4 P (Real.exp (40 * Λ))
/-- 要求所需的P存在。 -/
def NumberFieldSurjectiveCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (valueAux s) → (∀ i, ∃ P,
      DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C (δ ^ m ^ 3) * η)
/-- 要求所需的g存在。 -/
def IdealMvPolyCond_19 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
/-- 要求所需的f存在。 -/
def NumberFieldIdealCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (valueAux s) → M.IsMaximal →
      evalEqZero_4 s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ evalEqZero_4 s) ∧ ∃ t ∉ M, ∀ P ∈ evalEqZero_4 s,
      t * P ∈ Ideal.span (Set.range f)
/-- 要求属于evalEqZero_4。 -/
def NumberFieldSurjectiveCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (valueAux s) → (∀ i, ∃ P,
      DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → P ∈ evalEqZero_4 s ^ a
/-- 要求所需的P'存在。 -/
def NumberFieldMvPolyCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCond s ℓ Λ →
  1 ≤ B → ∀ P, DegreeCoeffCond a (mvPolyAux_25 s P) 0 → DegreeHouseCond ℓ (a + 1) (mvPolyAux_25 s P) B →
    ∃ P', DegreeCoeffCond (a + 1) (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧
        DegreeOfCoeffCond ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
/-- 要求所需的P存在。 -/
def NumberFieldMvPolyCond_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCond s ℓ Λ →
  0 ≤ B → ∀ η, DegreeHouseCond ℓ m η B → ∃ P, DegreeHouseCond ℓ m (η - mvPolyAux_25 s P) (Real.exp (10 * m * Λ)) ∧
    DegreeOfCoeffCond ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ))
/-- 要求所需的P'存在。 -/
def NumberFieldMvPolyCond_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), EqnMonicCond s ℓ Λ →
  0 ≤ B → ∀ P, DegreeHouseCond ℓ m (mvPolyAux_25 s P) B → ∃ P', DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P) ∧
    DegreeOfCoeffCond ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (200 * m ^ 3 * Λ))
/-- 要求所需的θ存在。 -/
def NumberFieldHouseCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (valueAux s) → (∀ i, ∃ P,
        DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 逐点定义addSubmonoidIffCoeff。 -/
def addSubmonoidIffCoeff (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
/-- 取low为Ideal.span (Set.range X) ^ m。 -/
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
/-- 以求和定义supportHouse_3。 -/
def supportHouse_3 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
/-- 要求差的上界。 -/
def DegreeMvPoCond {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
/-- 要求DegreeMvPoCond等条件至少一项成立。 -/
def DegreeMvPolyCond {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  DegreeMvPoCond i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
/-- 逐点定义mvPolyAux_120。 -/
def mvPolyAux_120 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
/-- 要求constantCoeff等条件同时成立。 -/
def ConstantCoeffMvPolyCond {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, DegreeCoeffCond m (aeval Φ (aeval G η)) η ∧ DegreeCoeffCond m (aeval G (aeval Φ η)) η
section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 汇集a、h等数据。 -/
structure MvPHouse (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  leSupMemUnivLe : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  hExpBound_3 : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  hTotalDegreeLtM : ∀ i, DegreeCoeffCond 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (mvPolyAux_120 i₁ a h i)
/-- 由map构造suppIdeal。 -/
def MvPHouse.suppIdeal {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : MvPHouse s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvPolyAux_120 i₁ N.a N.h i)
/-- 要求属于Ideal.span。 -/
def IdealSpanCond {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
/-- 汇集Φ、inv等数据。 -/
structure MvPolyRankRankInjHouseData (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, ConstantCoeffMvPolyCond m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (addSubmonoidIffCoeff r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  finsuppDistinct : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  eNNRealLeMul : ∀ μ ∈ addSubmonoidIffCoeff r m, |wt μ| ≤ H
  shift : ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ N : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧ (aeval Φ (mvPolyAux_25 s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, rank μ < rank ν → (aeval Φ (mvPolyAux_25 s P)).coeff ν = 0) ∧
    DegreeOfCoeffCond ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data
/-- 要求Nonempty。 -/
def NumberFieldMvPolyCond_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      DegreeCoeffCond m (mvPolyAux_25 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)) →
  finrankExp F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (MvPHouse s m i₁ i₂ β A)
/-- 要求所需的Φ存在。 -/
def MvPolyMvPolyCond_2 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, DegreeCoeffCond 2 (h i) 0) → ∃ Φ,
      ConstantCoeffMvPolyCond m Φ (mvPolyAux_120 i₁ a h)
/-- 要求所需的x存在。 -/
def NumberFieldMvPolyCond_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPHouse s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.suppIdeal '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
/-- 要求所需的Γ存在。 -/
def NumberFieldSupportHouseCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : MvPHouse s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, IdealSpanCond m i₁ i₂ N.suppIdeal Γ ∧ supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ supportHouse_3 ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ
/-- 要求乘积恒等式。 -/
def MvPolyDegreeCond : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → ConstantCoeffMvPolyCond m Φ G → IdealSpanCond m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ DegreeMvPoCond i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
/-- 要求所需的P存在。 -/
def NumberFieldMvPolyCond_114 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : MvPHouse s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → ConstantCoeffMvPolyCond m Φ (mvPolyAux_120 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, DegreeCoeffCond m (mvPolyAux_25 s P) (C γ * η)) →
      finrankExp F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ M : ℤ, ∃ P, P ∈ evalEqZero_4 s ∧
    (aeval Φ (mvPolyAux_25 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ addSubmonoidIffCoeff r m, ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → (aeval Φ (mvPolyAux_25 s P)).coeff ν = 0) ∧
    DegreeHouseCond ℓ m (mvPolyAux_25 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
/-- 要求rank等条件同时成立。 -/
def RankInjOnCond : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (addSubmonoidIffCoeff r m) ∧
    ∀ μ ∈ addSubmonoidIffCoeff r m, ∀ ν ∈ addSubmonoidIffCoeff r m, DegreeMvPolyCond i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (addSubmonoidIffCoeff r m).card ≤ (r + 1) ^ m ∧
  ((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card ≤ m
/-- 要求Nonempty。 -/
def NumberFieldHouseCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), EqnMonicCond s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logAux_4 F) →
  (∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), DegreeCoeffCond 2 (mvPolyAux_25 s P) (X i - C a * X i₁)) →
  Nonempty (MvPolyRankRankInjHouseData s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + indicator2 F))
    (m ^ 5 * logAux_4 F + 40 * m ^ 4 * (r + indicator2 F) * (r + 1) ^ m))
/-- 要求Nonempty。 -/
def NumberFieldFinProdFinEquivCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (MvPolyRankRankInjHouseData s m k' ℓ H E) →
  Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
/-- 要求所需的r存在。 -/
def NumberFieldHouseCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logAux_4 F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * indicator2 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    EqnMonicCond s ℓ (2 * 10 ^ 6 * indicator2 F ^ 2 * (logAux_4 F + Real.log (K + 1)))
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_24 : Prop := NumberFieldIndicatorEq_3 → NumberFieldIndicatorEq_2 → NumberFieldExpCond_4 →
    NumberFieldHouseCond_8
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_25 : Prop := NumberFieldHouseCond → NumberFieldValueCond → NumberFieldMvPolyCond_47
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_32 : Prop := NumberFieldHouseCond → NumberFieldValueCond → NumberFieldDifferentIdealCond_2
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_22 : Prop := IdealMvPolyCond_19 → NumberFieldIdealCond_9
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_27 : Prop := NumberFieldIdealCond_9 → NumberFieldSurjectiveCond_2
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_31 : Prop := NumberFieldHouseCond → NumberFieldValueCond → NumberFieldMvPolyCond_47 → NumberFieldDifferentIdealCond_2 →
    NumberFieldSurjectiveCond_2 → NumberFieldMvPolyCond_30
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_30 : Prop := NumberFieldHouseCond → NumberFieldMvPolyCond_59
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_23 : Prop := NumberFieldHouseCond → NumberFieldMvPolyCond_30 → NumberFieldMvPolyCond_59 → NumberFieldMvPolyCond_52
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_50 : Prop := NumberFieldMvPolyCond_38 → NumberFieldSupportHouseCond
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_47 : Prop := NumberFieldSupportHouseCond → MvPolyDegreeCond → NumberFieldMvPolyCond_114
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_39 : Prop := NumberFieldSurjectiveCond → NumberFieldMvPolyCond_52 → NumberFieldMvPolyCond_44 → MvPolyMvPolyCond_2 →
    NumberFieldMvPolyCond_114 → RankInjOnCond →
  NumberFieldHouseCond_11
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_20 : Prop := NumberFieldHouseCond_8 → NumberFieldValueCond → NumberFieldDifferentIdealCond_2 →
    NumberFieldHouseCond_3 → NumberFieldHouseCond_11 →
  NumberFieldFinProdFinEquivCond → NumberFieldIndicatorEq
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 要求指数的上界。 -/
def NumberFieldExpCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  TraceHouseCond (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDiscriminant F) ≤ house x
/-- 要求所需的y存在。 -/
def NumberFieldExpCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDiscriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε
/-- 要求NumberFieldExpCond_6。 -/
def ArithAllDegreesFormCond_75 : Prop := NumberFieldExpCond_7 → NumberFieldExpCond_6
/-- 要求维数的上界。 -/
def NumberFieldFinrankExpCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExp F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)
/-- 要求所需的T存在。 -/
def NumberFieldFinrankCond_158 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), HouseFinrankCond_2 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, TraceHouseCond b t) ∧
    ∀ g, TraceHouseCond b g → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (g - t)
/-- 要求InfinitePlace的上界。 -/
def NumberFieldIdealCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F
/-- 要求共轭绝对值的上界。 -/
def NumberFieldHouseCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCond b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_64 : Prop := NumberFieldFinrankExpCond → NumberFieldFinrankCond_158 → NumberFieldIdealCond_7 →
  NumberFieldHouseCond_4 → NumberFieldExpCond_6 → NumberFieldFinrankCond_59
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
/-- 要求所需的n存在。 -/
def MatrixLinearIndependentCond_5 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))
/-- 要求所需的ξ存在。 -/
def MatrixMulVecCond_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)
/-- 要求所需的y存在。 -/
def MatrixCond_28 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j
/-- 要求MatrixMulVecCond。 -/
def MatrixCondCond_10 : Prop := MatrixLinearIndependentCond_5 → MatrixMulVecCond_2 → MatrixCond_28 →
  MatrixMulVecCond
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 要求所需的ω'存在。 -/
def NumberFieldBasisCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), BasisFinrankHouseGramSchmidtData F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * expLog F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j
/-- 要求DegreeCoeffCond。 -/
def NumberFieldMvPolyCond_78 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))
/-- 要求DegreeOfCoeffCond等条件同时成立。 -/
def MvPolyExpCond_3 : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k Q B' →
    DegreeOfCoeffCond ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), DegreeOfCoeffCond ℓ k P B →
    DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B'
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_62 : Prop :=
  NumberFieldBasisCond_4 → NumberFieldMvPolyCond_78 → MvPolyExpCond_3 → ArithAllDegreesFormCond_32
end Arithmetic.AllDegreesForm
end
end

/- P.M66232 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明phaseAux恒等式。 -/
theorem phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 改写后证明Algebra.trace的上界。 -/
theorem traceLeFinrank (z : F) :
    |((Algebra.trace ℚ F z : ℚ) : ℝ)| ≤ finrank ℚ F * house z := by
  have h : ((Algebra.trace ℚ F z : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ z) (fun σ => σ z) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h2 : |((Algebra.trace ℚ F z : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun φ _ => norm_embedding_le_house z φ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
/-- 改写后证明和式恒等式。 -/
theorem zEqTrace {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (b' i * z) • b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have := congrArg (fun x => Algebra.trace ℚ F (b' j * x)) hα
    simpa [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hb, Finset.sum_ite_eq] using this
  have hspCore : Submodule.span ℚ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℚ (Set.range b) := hspCore ▸ Submodule.mem_top
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Finset.mul_sum, map_sum, map_smul, hb, Finset.sum_ite_eq]
/-- 改写后证明和式恒等式。 -/
theorem zEqTrace_2 {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (z * b i) • b' i := by
  have hb2 : ∀ i j, Algebra.trace ℚ F (b i * b' j) = if i = j then 1 else 0 := fun i j => by
    rw [mul_comm, hb j i]; simp [eq_comm]
  simpa [mul_comm] using zEqTrace hb2 z
/-- 化简后证明phaseAux恒等式。 -/
theorem emptyEq {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (J : Finset (Fin a)) :
    ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) = ((phaseAux sc ∅ J : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_map, constantZeroNumberField]
/-- 化简后证明valueAux恒等式。 -/
theorem valueEqPhase {r : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : F) * ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux]
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_517 (Y : F →ₗ[ℚ] ℝ) (k : ℤ) (v : F) : Y ((k : F) * v) = k * Y v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, Rat.smul_def]
  simp
/-- 清分母后证明所需的g存在。 -/
theorem valueLeFinrank {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) :
    ∃ g : F, TraceHouseCond (fun i => valueAux sc (c i)) g ∧
      ∀ x : F, |Y x - (Algebra.trace ℚ F (g * x) : ℝ)| ≤
        η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by
  classical
  let n : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (J.map e)
  refine ⟨∑ i, (n i : ℚ) • b' i, fun j => ⟨n j, ?_⟩, fun x => ?_⟩
  · simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']
  have hYbEqLam : ∀ i, |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((valueAux sc (c i) : 𝓞 F) : F) - n i =
        ∑ J, (c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e)) := by
      rw [valueEqPhase, map_sum]
      simp only [n, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib,
          emptyEq s sc e constantZeroNumberField]
      congr 1
      exact Finset.sum_congr rfl fun J _ => mulEq_517 Y _ _
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hx := zEqTrace hb x
  have hStarEq_2 : Y x = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * Y
      ((valueAux sc (c i) : 𝓞 F) : F) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Rat.smul_def]
  have htx : ((Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℚ) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * n i := by
    rw [Finset.sum_mul, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have hdiff : Y x - (Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i) := by
    rw [hStarEq_2, htx, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have htermA : ∀ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) *
      (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)| ≤
      η * (finrank ℚ F * 2 ^ a * 8) * house x := by
    intro i
    rw [abs_mul]
    have ht := (traceLeFinrank (b' i * x)).trans
      (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    have hhx := house_nonneg x
    have coneAux_47 := house_nonneg (b' i)
    calc |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)| * |Y ((valueAux sc (c i) : 𝓞 F) : F) - n i|
        ≤ (finrank ℚ F * (4 / G * house x)) * (2 ^ a * (2 * G) * η) :=
          mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbiAux hhx) (Nat.cast_nonneg _))) (hYbEqLam i) (abs_nonneg _)
            (by positivity)
      _ = η * (finrank ℚ F * 2 ^ a * 8) * house x := by field_simp; ring
  calc ∑ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((valueAux sc (c i) : 𝓞 F) : F) - n i)|
      ≤ ∑ _i : Fin (finrank ℚ F), η * (finrank ℚ F * 2 ^ a * 8) * house x :=
          Finset.sum_le_sum fun i _ => htermA i
    _ = η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by simp [Finset.card_univ]; ring
/-- 改写后证明乘积恒等式。 -/
theorem traceEq_23 (k : ℤ) (v : F) :
    Algebra.trace ℚ F ((k : F) * v) = k * Algebra.trace ℚ F v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, smul_eq_mul]
/-- 用归纳法证明TraceHouseCond。 -/
theorem traceRoundMap (g : F)
    (h : ∀ x : 𝓞 F, ∃ m : ℤ, |((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) - m| ≤ 1 / 4) :
    TraceHouseCond (id : 𝓞 F → 𝓞 F) g := by
  let t : 𝓞 F → ℝ := fun y => ((Algebra.trace ℚ F (g * y) : ℚ) : ℝ)
  have h0 : ∀ y, |t y - round (t y)| ≤ 1 / 4 := fun y => by
    obtain ⟨m, hm⟩ := h y
    exact (round_le _ m).trans hm
  have h2 : ∀ y : 𝓞 F, t (2 * y) = 2 * t y := fun y => by
    simp only [t]
    rw [show g * ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (g * y) by
      rw [show ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (y : F) by
        simp only [map_mul, RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]]; ring,
      traceEq_23]
    push_cast; ring
  have key : ∀ n : ℕ, ∀ y, |t y - round (t y)| ≤ 1 / 4 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro y
      have hA := ih (2 * y)
      have hB := h0 y
      rw [h2] at hA
      have hMatBd : round (2 * t y) = 2 * round (t y) := by
        have hlt : |((round (2 * t y) : ℤ) : ℝ) - ((2 * round (t y) : ℤ) : ℝ)| < 1 := by
          have : (1 : ℝ) / 4 / 2 ^ n ≤ 1 / 4 := by
            apply div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          push_cast
          calc |((round (2 * t y) : ℤ) : ℝ) - 2 * round (t y)|
              = |(2 * t y - 2 * round (t y)) - (2 * t y - round (2 * t y))| := by ring_nf
            _ ≤ |2 * t y - 2 * round (t y)| + |2 * t y - round (2 * t y)| := abs_sub _ _
            _ = 2 * |t y - round (t y)| + |2 * t y - round (2 * t y)| := by
                rw [← mul_sub, abs_mul, abs_two]
            _ < 1 := by linarith
        have h' : |round (2 * t y) - 2 * round (t y)| < 1 := by exact_mod_cast hlt
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
      rw [hMatBd] at hA
      push_cast at hA
      rw [← mul_sub, abs_mul, abs_two] at hA
      rw [pow_succ, ← div_div]
      linarith
  intro x
  refine ⟨round (t x), ?_⟩
  have hz : |t x - round (t x)| = 0 := by
    by_contra hNeA
    have hpos : 0 < |t x - round (t x)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hNeA)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
    have := key n x
    have h4 : (1 : ℝ) / 4 / 2 ^ n ≤ (1 / 2) ^ n := by
      rw [one_div_pow, div_div]
      exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
    linarith
  have : t x = round (t x) := by linarith [abs_eq_zero.1 hz]
  have h5 : ((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) = ((round (t x) : ℤ) : ℝ) := this
  exact_mod_cast h5
/-- 整理多项式得和式的上界。 -/
theorem tracePhase {r : ℕ} (s : Fin r → 𝓞 F) (g : F) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (g * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    {κ : Type} [Fintype κ] (n : κ → ℤ) (K : κ → Finset (Fin r)) :
    |((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ)| ≤ (∑ k, |(n k : ℝ)|) * η := by
  have he : ((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ) = ∑ k, (n k : ℝ) *
        (((Algebra.trace ℚ F (g * (phaseAux s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ξ (K k)) := by
    rw [Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, traceEq_23]
    push_cast
    ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)
/-- 化简后证明TraceHouseCond。 -/
theorem sumMulSmulMulAssoc {b : Fin (finrank ℚ F) → 𝓞 F} {b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0)
    (m : Fin (finrank ℚ F) → ℤ) : TraceHouseCond b (∑ i, (m i : ℚ) • b' i) := fun j =>
  ⟨m j, by simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']⟩
/-- 逐点验证共轭绝对值恒等式。 -/
theorem houseEq_6 (q : ℚ) : house (q : F) = |(q : ℝ)| := by
  have h : canonicalEmbedding F (q : F) = fun _ => ((q : ℝ) : ℂ) :=
    funext fun φ => by simp [canonicalEmbedding.apply_at]
  rw [house, h, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_15 (q : ℚ) (x : F) : house (q • x) ≤ |(q : ℝ)| * house x := by
  rw [Rat.smul_def]
  exact (house_mul_le _ _).trans (by rw [houseEq_6])
/-- 清分母后证明HouseFinrankCond。 -/
theorem valueGt_2 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (constantZeroNumberField : ∀ j, s (e j) = sc j) (k : Fin r) (hk : ∀ j, e j ≠ k)
    (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (tendstoAux_16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) (h : F)
    (hh : ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x) :
    HouseFinrankCond (fun i => valueAux sc (c i)) ((s k : F) * h)
      (η * (8 * finrank ℚ F * (2 ^ a + C * house ((s k : 𝓞 F) : F)))) := by
  classical
  let m : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (insert k (J.map e))
  refine ⟨∑ i, (m i : ℚ) • b' i, sumMulSmulMulAssoc hb m, ?_⟩
  have hsk := house_nonneg ((s k : 𝓞 F) : F)
  have hmono : ∀ J : Finset (Fin a), ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) =
      (s k : F) * ((phaseAux sc ∅ J : 𝓞 F) : F) := by
    intro J
    have hKLeJ : k ∉ J.map e := by
      simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hk j hj
    simp [phaseEqProd, Finset.prod_insert hKLeJ, Finset.prod_map, constantZeroNumberField]
  have hSgEqSm : ∀ i, |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i = ∑ J, (c i J : ℝ) *
        (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e))) := by
      rw [valueEqPhase, Finset.mul_sum, map_sum]
      simp only [m, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hmono]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm, mulEq_517]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((phaseAux s ∅ (insert k (J.map e)) : 𝓞 F) : F) -
          ξ (insert k (J.map e)))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hT : ∀ i, |((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) :
      ℝ) - m i|
      ≤ 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by
    intro i
    have h2 := hh ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))
    have h3 : house ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) ≤
        house ((s k : 𝓞 F) : F) * (2 * G) :=
      (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (tendstoAux_16 i) hsk)
    rw [show (s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F) =
      h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) by ring]
    calc _ ≤ |((Algebra.trace ℚ F (h * ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))) : ℚ) : ℝ) -
            Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F))| +
          |Y ((s k : F) * ((valueAux sc (c i) : 𝓞 F) : F)) - m i| := abs_sub_le _ _ _
      _ ≤ η * C * (house ((s k : 𝓞 F) : F) * (2 * G)) + 2 ^ a * (2 * G) * η := by
          rw [abs_sub_comm]
          exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hη hC))) (hSgEqSm i)
      _ = 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by ring
  have hexpAux := zEqTrace_2 hb ((s k : F) * h)
  have hdiff : (s k : F) * h - ∑ i, (m i : ℚ) • b' i =
      ∑ i, (Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i := by
    conv_lhs => rw [hexpAux]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  refine (house_sum_le_sum_house _ _).trans ?_
  have htermA : ∀ i, house ((Algebra.trace ℚ F
      ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) •
      b' i) ≤ η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by
    intro i
    refine (houseBound_15 _ _).trans ?_
    rw [show (((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i : ℚ) : ℝ)) =
      ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i by
        push_cast; rfl]
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    calc _ ≤ (2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F))) * (4 / G) :=
          mul_le_mul (hT i) hbiAux (house_nonneg _) (by positivity)
      _ = η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by field_simp; ring
  calc ∑ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((valueAux sc (c i) : 𝓞 F) : F)) - m i) • b' i)
      ≤ ∑ _i : Fin (finrank ℚ F), η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) :=
        Finset.sum_le_sum fun i _ => htermA i
    _ = _ := by simp [Finset.card_univ]; ring
/-- 由hg推出HouseFinrankCond。 -/
theorem arithAllDegreesForm_37 {ι : Type} {b : ι → 𝓞 F} {x : F} {ε ε' : ℝ} (h : HouseFinrankCond b x ε)
    (hε : ε ≤ ε') : HouseFinrankCond b x ε' := by
  obtain ⟨g, hg, hx⟩ := h
  exact ⟨g, hg, hx.trans hε⟩
/-- 用归纳法证明TraceHouseCond等条件同时成立。 -/
theorem sumMemCard {ι : Type} {b : ι → 𝓞 F} (s' : F) (ε : ℝ) (t : Finset F)
    (ht : ∀ g ∈ t, TraceHouseCond b g ∧ HouseFinrankCond b (s' * g) ε) :
    TraceHouseCond b (∑ g ∈ t, g) ∧ HouseFinrankCond b (s' * ∑ g ∈ t, g) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ⟨0, by simp⟩, 0, fun i =>
        ⟨0, by simp⟩, by simpa using (house_intCast (K := F) 0).le⟩
  | insert g t hgt ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨hg1, hg2⟩ := ht g (Finset.mem_insert_self g t)
    rw [Finset.sum_insert hgt, Finset.card_insert_of_notMem hgt]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hg1 i
      obtain ⟨m', hm'⟩ := h1 i
      exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
    · obtain ⟨u, hu, hu'⟩ := hg2
      obtain ⟨u', hu2, hMulInvEq⟩ := h2
      refine ⟨u + u', fun i => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hu i
        obtain ⟨m', hm'⟩ := hu2 i
        exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
      · rw [show s' * (g + ∑ x ∈ t, x) - (u + u') = (s' * g - u) + (s' * ∑ x ∈ t, x - u') by ring]
        refine (house_add_le _ _).trans ?_
        push_cast
        linarith
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem houseLePow {m : ℕ} (t : Fin m → 𝓞 F) (B : ℝ) (hB : 1 ≤ B)
    (ht : ∀ i, house ((t i : 𝓞 F) : F) ≤ B) (J : Finset (Fin m)) :
    house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ m := by
  classical
  have h1 : house ((phaseAux t ∅ J : 𝓞 F) : F) ≤ B ^ J.card := by
    rw [phaseEqProd]
    induction J using Finset.induction_on with
    | empty => simpa using (house_intCast (K := F) 1).le
    | insert i J hIMemRange ih =>
      rw [Finset.prod_insert hIMemRange, Finset.card_insert_of_notMem hIMemRange, pow_succ']
      push_cast
      exact (house_mul_le _ _).trans (mul_le_mul (ht i) (by simpa using ih) (house_nonneg _)
        (by linarith))
  exact h1.trans (pow_le_pow_right₀ hB (by simpa using J.card_le_univ))
end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
end
end

/- P.M41267 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IdealsHouseEqSup
open NumberField Module MvPolynomial
section Norms
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 化简后证明共轭绝对值为零。 -/
theorem numberFieldEqZero : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0
/-- 化简后证明共轭绝对值为一。 -/
theorem houseEqOne_3 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 化简后证明共轭绝对值恒等式。 -/
theorem houseEq (z : F) : house (-z) = house z := by
  simp only [house, map_neg, norm_neg]
/-- 改写后证明supportHouse_3恒等式。 -/
theorem supportHouseEqHouse_8 (ℓ : ℝ) (η : MvPolynomial (Fin r) F)
    (s : Finset (Fin r →₀ ℕ)) (hs : η.support ⊆ s) :
    supportHouse_3 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, numberFieldEqZero, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
theorem valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 化简后证明supportHouse_3为零。 -/
theorem supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 改写后证明supportHouse_3恒等式。 -/
theorem supportHouseEqHouse_3 (ℓ : ℝ) (μ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial μ c : MvPolynomial (Fin r) F) = house c * Real.exp (ℓ * μ.degree) := by
  rw [supportHouseEqHouse_8 ℓ _ {μ} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial]
  simp
/-- 改写后证明supportHouse_3恒等式。 -/
theorem supportHouseEqHouse (ℓ : ℝ) (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, supportHouseEqHouse_3]; simp
/-- 改写后证明supportHouse_3恒等式。 -/
theorem supportHouseEqExp (ℓ : ℝ) (j : Fin r) :
    supportHouse_3 ℓ (X j : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  rw [X, supportHouseEqHouse_3, houseEqOne_3, Finsupp.degree_single]; simp
/-- 改写后证明和式的上界。 -/
theorem addBound_36 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p + q) ≤ supportHouse_3 ℓ p + supportHouse_3 ℓ q := by
  classical
  rw [supportHouseEqHouse_8 ℓ (p + q) _ support_add,
    supportHouseEqHouse_8 ℓ p (p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_8 ℓ q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 改写后证明supportHouse_3恒等式。 -/
theorem unfoldSupportNegEq (ℓ : ℝ) (p : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-p) = supportHouse_3 ℓ p := by
  unfold supportHouse_3
  rw [support_neg]
  exact Finset.sum_congr rfl fun μ _ => by rw [coeff_neg, houseEq]
/-- 改写后证明差的上界。 -/
theorem subLeAdd_2 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p - q) ≤ supportHouse_3 ℓ p + supportHouse_3 ℓ q := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ q]; exact addBound_36 ℓ p (-q)
/-- 用归纳法证明和式的上界。 -/
theorem sumBound_13 {ι : Type} (ℓ : ℝ) (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 整理多项式得乘积的上界。 -/
theorem mulBoundAux_10 (ℓ : ℝ) (p q : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (p * q) ≤ supportHouse_3 ℓ p * supportHouse_3 ℓ q := by
  have hpq : p * q = ∑ μ ∈ p.support, ∑ ν ∈ q.support,
      monomial (μ + ν) (p.coeff μ * q.coeff ν) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => monomial_mul_monomial
  rw [hpq]
  refine (sumBound_13 ℓ _ _).trans ?_
  refine ((Finset.sum_le_sum fun μ _ => sumBound_13 ℓ _ _)).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
  rw [← supportHouse_3, supportHouseEqHouse_3, map_add]
  push_cast
  rw [mul_add, Real.exp_add]
  have h := house_mul_le (p.coeff μ) (q.coeff ν)
  have h1 := (Real.exp_pos (ℓ * μ.degree)).le
  have h2 := (Real.exp_pos (ℓ * ν.degree)).le
  calc house (p.coeff μ * q.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
      ≤ house (p.coeff μ) * house (q.coeff ν) *
          (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg h1 h2)
    _ = _ := by ring
/-- 用归纳法证明幂的上界。 -/
theorem powBoundAux_62 (ℓ : ℝ) (p : MvPolynomial (Fin r) F) (n : ℕ) :
    supportHouse_3 ℓ (p ^ n) ≤ supportHouse_3 ℓ p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, supportHouseEqHouse, houseEqOne_3]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ p))
/-- 改写后证明supportHouse_3至多为一。 -/
theorem mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  rw [← C_1, supportHouseEqHouse, h]
/-- 改写后证明乘积的上界。 -/
theorem prodBound_2 (ℓ : ℝ) (s : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using mvPolyLeOne_3 ℓ
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 改写后证明求值的上界。 -/
theorem supportHouseLeHouse_5 (ℓ t : ℝ) (x : Fin r → MvPolynomial (Fin r) F)
    (hx : ∀ k, supportHouse_3 ℓ (x k) ≤ t) (ν : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (aeval x (monomial ν c)) ≤ house c * t ^ ν.degree := by
  rw [aeval_monomial, algebraMap_eq]
  refine (mulBoundAux_10 ℓ _ _).trans ?_
  rw [supportHouseEqHouse]
  refine mul_le_mul_of_nonneg_left ?_ (house_nonneg c)
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine (prodBound_2 ℓ _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _) fun i _ => ?_)
  exact (powBoundAux_62 ℓ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 ℓ _) (hx i) _)
/-- 分情形证明求值的上界。 -/
theorem supportHouseLeExp_5 (ℓ β t : ℝ) (m : ℕ) (x : Fin r → MvPolynomial (Fin r) F)
    (H : MvPolynomial (Fin r) F) (j : Fin r) (ht0Aux : 0 ≤ t) (ht1Aux : t ≤ 1)
    (hx : ∀ k, supportHouse_3 ℓ (x k) ≤ t) (hH2 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0)
    (hCoeffEqZero : ∀ μ : Fin r →₀ ℕ, m ≤ μ.degree → H.coeff μ = 0)
    (hHc : ∀ μ, house (H.coeff μ) ≤ Real.exp β) :
    supportHouse_3 ℓ (aeval x (pderiv j H)) ≤ (m : ℝ) ^ (r + 1) * Real.exp β * t := by
  classical
  have hsupp : ∀ μ ∈ H.support, 2 ≤ μ.degree ∧ μ.degree < m := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff] at hμ
    exact ⟨not_lt.mp fun h => hμ (hH2 μ h), not_le.mp fun h => hμ (hCoeffEqZero μ h)⟩
  have htermA : ∀ μ ∈ H.support, supportHouse_3 ℓ (aeval x (pderiv j (monomial μ (H.coeff μ)))) ≤
      (m : ℝ) * Real.exp β * t := by
    intro μ hμ
    obtain ⟨h2, hm⟩ := hsupp μ hμ
    rw [pderiv_monomial]
    refine (supportHouseLeHouse_5 ℓ t x hx _ _).trans ?_
    rw [mul_comm (H.coeff μ), house_nat_mul]
    by_cases hj : μ j = 0
    · rw [hj, Nat.cast_zero, zero_mul, zero_mul]; positivity
    · have hle : Finsupp.single j 1 ≤ μ :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
      have hdegAux : (μ - Finsupp.single j 1).degree + 1 = μ.degree := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [map_add, Finsupp.degree_single]
      have hpowA : t ^ (μ - Finsupp.single j 1).degree ≤ t :=
        pow_le_of_le_one ht0Aux ht1Aux (by omega)
      have hFinsuppEq : (μ j : ℝ) ≤ m := by exact_mod_cast (Finsupp.le_degree j μ).trans hm.le
      exact mul_le_mul (mul_le_mul hFinsuppEq (hHc μ) (house_nonneg _) (Nat.cast_nonneg _)) hpowA
        (pow_nonneg ht0Aux _) (by positivity)
  have hcard : H.support.card ≤ m ^ r := by
    calc H.support.card = (H.support.image (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ))).card :=
          (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
      _ ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
          refine Finset.card_le_card fun f hf => ?_
          obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hf
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_range.mpr ((Finsupp.le_degree i μ).trans_lt (hsupp μ hμ).2)
      _ = m ^ r := by simp [Fintype.card_piFinset]
  calc supportHouse_3 ℓ (aeval x (pderiv j H))
      = supportHouse_3 ℓ (∑ μ ∈ H.support, aeval x (pderiv j (monomial μ (H.coeff μ)))) := by
        conv_lhs => rw [as_sum H]
        rw [map_sum, map_sum]
    _ ≤ ∑ μ ∈ H.support, (m : ℝ) * Real.exp β * t :=
        (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum htermA)
    _ = H.support.card * ((m : ℝ) * Real.exp β * t) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r * ((m : ℝ) * Real.exp β * t) := by
        gcongr
        exact_mod_cast hcard
    _ = (m : ℝ) ^ (r + 1) * Real.exp β * t := by ring
end Norms
section Ideals
/-- 用归纳法证明属于Ideal.span。 -/
theorem aevalMemIdeal_2 {R S σ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (p : MvPolynomial σ R) (x δ : σ → S) :
    aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j ∈
      Ideal.span (Set.range δ) ^ 2 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have h : aeval (x + δ) (p + q) - aeval x (p + q) - ∑ j, aeval x (pderiv j (p + q)) * δ j =
        (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) q - aeval x q - ∑ j, aeval x (pderiv j q) * δ j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [h]; exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have hs : ∑ j, aeval x (pderiv j p) * δ j ∈ Ideal.span (Set.range δ) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hp1 : aeval (x + δ) p - aeval x p ∈ Ideal.span (Set.range δ) := by
      have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hp) hs
      rwa [sub_add_cancel] at this
    have hsingle : ∑ j, aeval x (pderiv j (X n : MvPolynomial σ R)) * δ j = δ n := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        aeval x p * δ n + x n * ∑ j, aeval x (pderiv j p) * δ j := by
      rw [← hsingle, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    have hkeyAux : aeval (x + δ) (p * X n) - aeval x (p * X n) -
        ∑ j, aeval x (pderiv j (p * X n)) * δ j =
        x n * (aeval (x + δ) p - aeval x p - ∑ j, aeval x (pderiv j p) * δ j) +
          (aeval (x + δ) p - aeval x p) * δ n := by
      rw [hsum, map_mul, map_mul, aeval_X, aeval_X, Pi.add_apply]; ring
    rw [hkeyAux]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul hp1 (Ideal.subset_span ⟨n, rfl⟩)
/-- 改写后证明并的上界。 -/
theorem powBoundAux_250 {R : Type} [CommRing R] (I L : Ideal R) : (I ⊔ L) ^ 2 ≤ I ^ 2 ⊔ L := by
  rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  have h1 : I * L ≤ L := Ideal.mul_le_right
  have h2 : L * I ≤ L := Ideal.mul_le_left
  have h3 : L * L ≤ L := Ideal.mul_le_left
  exact sup_le (sup_le le_sup_left (h1.trans le_sup_right))
    (sup_le (h2.trans le_sup_right) (h3.trans le_sup_right))
/-- 用反证法证明属于Ideal.span。 -/
theorem idealSpan_13 {R : Type} [CommRing R] {r : ℕ}
    (p : MvPolynomial (Fin r) R) (hp : constantCoeff p = 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h : p ∈ Ideal.span ((X : Fin r → MvPolynomial (Fin r) R) '' Set.univ) := by
    rw [mem_ideal_span_X_image]
    intro μ hμ
    by_contra hNeA
    have hμ0 : μ = 0 := by
      ext i; by_contra hi; exact hNeA ⟨i, Set.mem_univ i, hi⟩
    rw [hμ0, MvPolynomial.mem_support_iff, ← constantCoeff_eq] at hμ
    exact hμ hp
  rwa [Set.image_univ] at h
/-- 改写后证明属于Ideal.span。 -/
theorem aevalIdeal {R : Type} [CommRing R] {r : ℕ}
    (x : Fin r → MvPolynomial (Fin r) R)
    (hx : ∀ k, x k ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)))
    (p : MvPolynomial (Fin r) R)
    (hp : p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R))) :
    aeval x p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  have h := Ideal.mem_map_of_mem (aeval x : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R) hp
  rw [Ideal.map_span] at h
  refine (Ideal.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simpa using hx k
/-- 改写后证明属于Ideal.span。 -/
theorem pderivIdeal {R : Type} [CommRing R] {r : ℕ} (H : MvPolynomial (Fin r) R)
    (hH2 : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → H.coeff μ = 0) (j : Fin r) :
    pderiv j H ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) := by
  refine idealSpan_13 _ ?_
  rw [constantCoeff_eq, coeff_pderiv, hH2 _ (by simp), zero_mul]
end Ideals
section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeR (z : F) (c : ℝ)
    (h : ∀ w : InfinitePlace F, w z ≤ c) : house z ≤ c := by
  rw [house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : F →+* ℂ => ‖φ z‖₊)
  rw [hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_12 (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : house z⁻¹ ≤ c⁻¹ := by
  refine houseLeR _ _ fun w => ?_
  rw [map_inv₀]
  exact inv_anti₀ hc (h w)
/-- 由线性关系推出两项非零。 -/
theorem zNeZero (z : F) (c : ℝ) (hc : 0 < c)
    (h : ∀ w : InfinitePlace F, c ≤ w z) : z ≠ 0 := by
  intro hz
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := h w
  rw [hz, map_zero] at this
  linarith
end primeAlgebraicNumbers
/-- 由多项式不等式推出指数的上界。 -/
theorem expBound_51 (m r : ℕ) (ℓ β A : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hℓ : 0 ≤ ℓ)
    (hβ : 0 ≤ β) (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    2 * Real.exp (ℓ - A) ≤ 1 ∧ 2 * Real.exp (ℓ - A) ≤ Real.exp ℓ ∧
      Real.exp β * (2 * Real.exp (ℓ - A)) ≤ Real.exp ℓ ∧
      (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A))) ≤ 1 / 20 ∧
      Real.exp β * Real.exp (-A) ≤ 1 / 4 ∧ 4 ≤ Real.exp A ∧ Real.exp β ≤ Real.exp A := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hMLeR_2 : (r : ℝ) ≤ m * r := by nlinarith
  have h12 : 12 ≤ 3 * (m : ℝ) * (r + 3) := by nlinarith
  have hExpEqBy_49 : Real.exp (-12) ≤ 1 / 13 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (12 : ℝ)])
  have hExpEqExpLeExp_3 : Real.exp (ℓ - A) ≤ 1 / 13 := (Real.exp_le_exp.mpr (by linarith)).trans hExpEqBy_49
  have hExpEqBy_44 : Real.exp (ℓ - A) ≤ Real.exp ℓ * (1 / 13) := by
    calc Real.exp (ℓ - A) ≤ Real.exp (ℓ + -12) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ℓ * Real.exp (-12) := Real.exp_add _ _
      _ ≤ Real.exp ℓ * (1 / 13) := by gcongr
  have hE := Real.exp_pos ℓ
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, Real.exp_le_exp.mpr (by linarith)⟩
  · calc Real.exp β * (2 * Real.exp (ℓ - A)) = 2 * Real.exp (ℓ + (β - A)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (ℓ + -12) := by gcongr; linarith
      _ = 2 * (Real.exp ℓ * Real.exp (-12)) := by rw [Real.exp_add]
      _ ≤ 2 * (Real.exp ℓ * (1 / 13)) := by gcongr
      _ ≤ Real.exp ℓ := by linarith
  · have hExpEqLogLeIffLeExp_3 : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hExpEqAddOneLeExp_3 : (r : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
    have hpowA : (m : ℝ) ^ (r + 1) ≤ Real.exp (((r : ℝ) + 1) * m) := by
      calc (m : ℝ) ^ (r + 1) ≤ Real.exp m ^ (r + 1) := pow_le_pow_left₀ (by positivity) hExpEqLogLeIffLeExp_3 _
        _ = Real.exp (((r : ℝ) + 1) * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hExpEqBy_45 : Real.exp (-8) ≤ 1 / 81 := by
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h8Aux : Real.exp 8 = Real.exp 2 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hExpEqBy_4 : (81 : ℝ) ≤ Real.exp 8 := by
        rw [h8Aux]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h2 4]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hExpEqBy_4
    calc (r : ℝ) * ((m : ℝ) ^ (r + 1) * Real.exp β * (2 * Real.exp (ℓ - A)))
        ≤ Real.exp r * (Real.exp (((r : ℝ) +   1) * m) * Real.exp β * (2 * Real.exp (ℓ - A))) := by
          gcongr
      _ = 2 * Real.exp (r + ((r : ℝ) + 1) * m  + β + (ℓ - A)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-8) := by gcongr; nlinarith
      _ ≤ 1 / 20 := by linarith
  · rw [← Real.exp_add]
    linarith [(Real.exp_le_exp.mpr (by linarith : β + -A ≤ -12)).trans hExpEqBy_49]
  · linarith [Real.add_one_le_exp A]
/-- 改写后证明N.suppIdeal恒等式。 -/
theorem elimE2 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPHouse s m i₁ i₂ β A) (i : Fin r) :
    N.suppIdeal i = (X i - C ((N.a i : 𝓞 F) : F) * X i₁) +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
  rw [MvPHouse.suppIdeal, mvPolyAux_120, aeval_eq_bind₁, map_bind₁, ← aeval_eq_bind₁]
  simp only [map_add, map_sub, map_mul, map_X, map_C, aeval_X]
end Arithmetic.AllDegreesForm.IdealsHouseEqSup
end
end

/- P.M10169 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 逐点验证和式为零。 -/
theorem ringOfIntegersEqZero {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (phaseAux s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (phaseAux s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have hvAux : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJA : ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (phaseAux s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (phaseAux s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have hPhaseEq : phaseAux (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((phaseAux s ∅ J : 𝓞 F) : F) := by
      simp [phaseEqProd, map_prod]
    simp only [RingHom.coe_coe] at hPhaseEq ⊢
    rw [hPhaseEq, hJA, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have hv0Aux := Matrix.eq_zero_of_vecMul_eq_zero hE hvAux
  have hviCore : v i = 0 := congrFun hv0Aux i
  have : ((∑ J, ((ω.repr (phaseAux s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← hviCore]; push_cast; rfl
  exact_mod_cast this
/-- 改写后证明所需的Y存在。 -/
theorem ringOfIntegersEq (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp
/-- 改写后证明所需的Y存在。 -/
theorem mEq_22 (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := ringOfIntegersEq (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have topAux_64 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, topAux_64]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]
/-- 用反证法证明该结论。 -/
theorem ringOfIntegersBasis {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (constantZeroNumberField : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (expAux_163 C ProjectiveVarietiesCond_4 Λ : ℝ) (hValuePos_40 : 0 < expAux_163) (hC : 0 ≤ C)
    (housePhase : ∀ J, house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ ProjectiveVarietiesCond_4)
    (polynomialPadicAlgCl_2 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ expAux_163 →
      (∀ J, |(ξ J : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, TraceHouseCond (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (finsuppSingle_53 : expAux_163 * (1 + C * ProjectiveVarietiesCond_4) < 1) (hKC : MatrixMulVecCond)
    (realAux_47 : ((2 : ℝ) ^ r) ^ 2 / expAux_163 ≤ Real.exp Λ) (finrankAux_24 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    NumberFieldLiftValueHouseData s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have hrepr : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (valueAux s c) i = ∑ J, c J * ω.repr (phaseAux s ∅ J) i := by
    intro c i
    simp only [valueAux, phaseEqProd, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have hzeroA : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (phaseAux s ∅ J) i = 0) →
      valueAux s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [hrepr, h i, Finsupp.coe_zero, Pi.zero_apply]
  have hTraceEq_11 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((valueAux s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) := by
    intro h c
    rw [valueEqPhase, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, traceEq_23]
  let mat52 : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (phaseAux s ∅ (mat52.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → valueAux s (k ∘ mat52) = 0 := by
    intro k hk
    refine hzeroA _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp mat52]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M expAux_163 hValuePos_40 (by
    intro ξ y hGt_13 k hk
    obtain ⟨Y, hY⟩ := ringOfIntegersEq (fun i => y (eι i))
    have hAddEqZero_10 : ∀ J, Y ((phaseAux s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (mat52 J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y (ξ ∘ mat52) expAux_163 hValuePos_40.le le_rfl (fun J => by
      rw [hAddEqZero_10]; exact hGt_13 (mat52 J))
    choose m hm using fun J => hSubalgebraEqMulLeMulOfNonnegRight (phaseAux s ∅ J)
    have heq : ∀ J, ξ (mat52 J) = m J := by
      intro J
      have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)| ≤ expAux_163 := by
        rw [hAddEqZero_10]; exact hGt_13 (mat52 J)
      have h3 : ((Algebra.trace ℚ F (h * ((phaseAux s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : expAux_163 * C * house ((phaseAux s ∅ J : 𝓞 F) : F) ≤ expAux_163 * C * ProjectiveVarietiesCond_4 :=
        mul_le_mul_of_nonneg_left (housePhase J) (by positivity)
      have h5 : |((ξ (mat52 J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (mat52 J) : ℝ) - m J|
            = |((ξ (mat52 J) : ℝ) - Y ((phaseAux s ∅ J : 𝓞 F) : F)) +
                (Y ((phaseAux s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have h6Aux : |ξ (mat52 J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6Aux)
    have hvAux := hmul k hk
    have ht := hTraceEq_11 h (k ∘ mat52)
    rw [hvAux] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ mat52) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h8Aux : ∑ J, m J * (k ∘ mat52) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp mat52, ← h8Aux]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have valuationAlgebraMap_5 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, valueAux s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, hk0Aux, factorialAux_2⟩ := hK (x ∘ mat52.symm) (fun i => by
      have h1 := ringOfIntegersEqZero s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp mat52]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ mat52, hmul k hk0Aux, fun J => ?_⟩
    have h1 := factorialAux_2 (mat52 J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ realAux_47)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, valueAux s (c + c') = valueAux s c + valueAux s c' := by
    intro c c'
    simp [valueAux, add_mul, Finset.sum_add_distrib]
  have carrier18 : ∀ x : 𝓞 F, ∃ c, valueAux s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => valueAux s c
        map_zero' := by simp [valueAux]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, isSymmAux_36, hStarEq_2⟩ := mEq_22 V.range x₀ hx₀
    have hmono : ∀ J, phaseAux s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, valueAux, Pi.single_apply]⟩
    choose ξ hξ using fun J => isSymmAux_36 _ (hmono J)
    obtain ⟨h, hSubalgebraEqMulLeMulOfNonnegRight, hLogEqBy_16⟩ := polynomialPadicAlgCl_2 Y ξ 0 le_rfl hValuePos_40.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := hSubalgebraEqMulLeMulOfNonnegRight x₀
    refine hStarEq_2 ⟨m, ?_⟩
    have h1 := hLogEqBy_16 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, valuationAlgebraMap_5⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have hAevalEq_9 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hPle : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases hJA : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := hJA
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro labOfApply _ hNeA; simp [Finset.map_inj, hNeA]
        · simp
      rw [this]; exact hc i J'
    · push_neg at hJA
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [hJA J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := carrier18 x
  have hPhaseEq : ∀ (φ : F →+* ℂ) J, phaseAux (fun i => φ (s i)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [phaseEqProd, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * phaseAux (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [hPhaseEq]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, valueEqPhase, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, hAevalEq_9 i (fun J => φ ((phaseAux s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [valueEqPhase, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [emptyEq s sc e constantZeroNumberField]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((valueAux sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [zEqTrace hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, hValueNonneg_66, hc₁⟩ := valuationAlgebraMap_5 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, hValueNonneg_66, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have hbiAux : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (traceLeFinrank _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hbiAux (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hPle i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right finrankAux_24 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring
/-- 化简后证明phaseAux恒等式。 -/
theorem phaseEq_2 {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((phaseAux s ∅ (A ∪ B) : 𝓞 F) : F) = ((phaseAux s ∅ A : 𝓞 F) : F) * ((phaseAux s ∅ B : 𝓞 F) : F) := by
  simp [phaseEqProd, Finset.prod_union hAB]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_25 {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((valueAux t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((phaseAux t ∅ J : 𝓞 F) : F) := by
  rw [valueEqPhase]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]
/-- 由线性关系推出所需的m存在。 -/
theorem traceLeFinrank_2 {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j)
    (aevalMemSubm_2 : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubm_2 j)
    (tiA : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (chooseBasisIndex : ∀ j, s (e₄ j) = tiA j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (tendstoAux_16 : ∀ i, house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : TraceHouseCond (fun i => valueAux sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (integerAux_19 : HouseFinrankCond (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (FAux AffineHeightInlEqCond BoundedDegreeCond_3 : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - valueAux aevalMemSubm_2 cf ∧ ∀ J, |(cf J : ℝ)| ≤ FAux)
    (hHT : ∀ J, house ((phaseAux aevalMemSubm_2 ∅ J : 𝓞 F) : F) ≤ AffineHeightInlEqCond)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ BoundedDegreeCond_3 ∧
      ∀ i J, |(ci i J : ℝ)| ≤ BoundedDegreeCond_3 * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * FAux * η + finrank ℚ F * 2 ^ a₄ *
        (BoundedDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * AffineHeightInlEqCond))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * BoundedDegreeCond_3 := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have hunitAux_5 : 0 ≤ BoundedDegreeCond_3 := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ FAux := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have hHouseNonnegEq : 0 ≤ AffineHeightInlEqCond := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • valueAux sc (c i)
  have hValueEq_9 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have hValueEq_2 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F) := by
    rw [hValueEq_9]
    conv_lhs => enter [1]; rw [zEqTrace hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hLogHeightEq_11 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [hValueEq_2]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((valueAux sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (houseBound_15 _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((valueAux sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (tendstoAux_16 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have hTraceEq_3 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((valueAux sc (c i) : 𝓞 F) : F) := by
      rw [hValueEq_9]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, traceEq_23, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, hChooseBasisIndex_5, hci⟩ := hinf z
  obtain ⟨δ, hδ, hMinLeRightEq⟩ := integerAux_19
  have hDegEq_2 : house ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F) ≤ 2 ^ a₃ * FAux * AffineHeightInlEqCond := by
    refine (houseBound_25 aevalMemSubm_2 cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((phaseAux aevalMemSubm_2 ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), FAux * AffineHeightInlEqCond :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * FAux * AffineHeightInlEqCond := by simp [Finset.card_univ]; ring
  have hHouseEqBy : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * AffineHeightInlEqCond := by
    rw [← hz]
    have e1 : ((x' - valueAux aevalMemSubm_2 cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add hLogHeightEq_11 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using hDegEq_2
  set finrankAux_34 := BoundedDegreeCond_3 * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * FAux * AffineHeightInlEqCond)) with finrankAux_33
  have hci' : ∀ i J, |(ci i J : ℝ)| ≤ finrankAux_34 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) hunitAux_5)
  have hAbsNonnegEq_5 : 0 ≤ finrankAux_34 := (abs_nonneg _).trans (hci' ⟨0, Module.finrank_pos⟩ ∅)
  have hWittVectorEq_4 : x' = valueAux aevalMemSubm_2 cf + (∑ i, valueAux tiA (ci i) * valueAux sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have coefficientNormAux : ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((phaseAux s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [valueEqPhase]
    simp_rw [emptyEq s aevalMemSubm_2 e₃ chooseBasisIndex_3]
  have hT2Core : ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((phaseAux s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, valueEqPhase, valueEqPhase, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [phaseEq_2 s hd, emptyEq s tiA e₄ chooseBasisIndex, emptyEq s sc e₁ chooseBasisIndex_2]
    ring
  obtain ⟨maxLeMaxRightMap, hMBound⟩ := hδ z₁
  simp only [id] at hMBound
  have E1Core := tracePhase s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := tracePhase s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← coefficientNormAux] at E1Core
  rw [← hT2Core] at E2
  have E3 : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * BoundedDegreeCond_3 := by
    refine (traceLeFinrank _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul hMinLeRightEq hChooseBasisIndex_5 (house_nonneg _) ((house_nonneg _).trans hMinLeRightEq)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * FAux := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), FAux := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * FAux := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * finrankAux_34 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), finrankAux_34 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (hci' _ _) (hc _ _) (abs_nonneg _) hAbsNonnegEq_5
      _ = _ := by simp [Finset.card_univ]; ring
  have ringKrullDimAux : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [hWittVectorEq_4]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap, ?_⟩
  rw [hTraceEq_3, ringKrullDimAux, hMBound]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((maxLeMaxRightMap : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + maxLeMaxRightMap : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((valueAux aevalMemSubm_2 cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, valueAux tiA (ci i) * valueAux sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith
end Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
end
end

/- P.M42151 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 由多项式不等式推出维数的上界。 -/
theorem finrankLeLog_2 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hLogNonneg : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have finsuppSingle_53 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 hd0Aux
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial IsDedekindDomain
/-- 由div_nonneg推出logarithmicRadical非负。 -/
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x := by
  unfold AbcStatement.logarithmicRadical
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)
/-- 清分母后证明赋值恒等式。 -/
private lemma valuationEqIntValuation {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]
/-- 由simp_rw推出HeightOneSpectrum。 -/
private lemma heightOneSpectrumStrictBound_3 {F : Type} [Field F] [NumberField F] (r : 𝓞 F)
    (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
/-- 用反证法证明乘积的上界。 -/
theorem mulLeAbcStatement {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    truncatedRadical 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ AbcStatement.logarithmicRadical ((a : F) / b) := by
  unfold truncatedRadical AbcStatement.logarithmicRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have indepAux_39 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := valuationEqIntValuation v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at hvAux
    exact lt_irrefl _ hvAux
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := valuationEqIntValuation v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at hvAux
    simp at hvAux
  have hS := heightOneSpectrumStrictBound_3 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (indepAux_39.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using indepAux_39)
    fun _ _ _ => Real.log_natCast_nonneg _
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 改写后证明Irreducible。 -/
private theorem irreducibleMvPoly (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have hNeA : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, hNeA]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)
/-- 由hq推出该结论。 -/
private theorem qDivisibility_2 {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))
/-- 化简后证明Squarefree。 -/
theorem squarefreeMvPoly_2 (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h01Aux : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have lamAux_83 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left lamAux_83,
    squarefree_mul_iff.mpr ⟨h01Aux, h0.squarefree, h1.squarefree⟩,
    (irreducibleMvPoly K).squarefree⟩
end Arithmetic.AllDegreesForm
end

/- P.M71062 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace CAT0
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, CAT0 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]
/-- 逐点验证所需的p存在。 -/
theorem distLeR_6 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, ClNonemp (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => metricSpaceDist ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have distEqSm : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSm, distEqSm]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : ClNonemp {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (geodesicPt p q t) a = geodesicPt (c p a) (c q a) t :=
        (ofLpEq p q ht a).trans (pEqDist (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have tendstoGtAtTop : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, opTgt⟩ := distLeR2 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((distEqSm _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (distEqSm p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg tendstoGtAtTop).1 opTgt)⟩
/-- 由线性关系推出所需的p存在。 -/
theorem distBound_87 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, ClNonemp (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have opTgt : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := opTgt
  obtain ⟨p, mem, fix, le⟩ := distLeR_6 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le
end CAT0
end APF
end
end

/- P.M92255 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明所需的e存在。 -/
theorem existsBasis_2 {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (hvAux : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hspanA : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspanA, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hvAux)
  have hU : ArithAllDegreesFormCond_18 (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := sumEq_54 ψ hψ v b' hb hspanA 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]
end Arithmetic.AllDegreesForm
end
end

/- P.M46991 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
namespace Arithmetic.AllDegreesForm.BddDegA
open NumberField Module AbcStatement
/-- 将误差写成二层幂塔乘以对数根判别式及次数对数幂之和。 -/
def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))
end Arithmetic.AllDegreesForm.BddDegA
end

/- P.M43372 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.AllDegreesForm.BddDegA
open NumberField Module AbcStatement
/-- 改用三层幂塔作统一系数，保留判别式与次数两项。 -/
def CoarseInequality : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ tower 2 (2 ^ 11 * (t + 2)))
end Arithmetic.AllDegreesForm.BddDegA
end
