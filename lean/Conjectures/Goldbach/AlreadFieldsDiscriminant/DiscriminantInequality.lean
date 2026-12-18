import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps6
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps7
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps8
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps9
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps10
import Conjectures.Goldbach.AlreadFieldsDiscriminant.TowerConstants
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations8
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics5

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

/- P.M71893 -/
/- 比较迭代常数与显式幂塔。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用反证法证明Card10。 -/
theorem cardCond_16 (depAux_145 : OrderReduction) {n a : ℕ} (hna : n ≤ a) :
    Card10 (maxConstantFamily n) n a (constantFamilyComparisonConstant_3 n a) := by
  rintro F _ _ T J hOverEqArith h1 hτ rfl hι hJA
  have hk : 1 ≤ T.k := hOverEqArith.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hOverEqArith.ne hOverEqArith.dep hι hna (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ :=
    eqZeroOrPosLeSelfPow T.k (ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s (2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) := ⟨hOverEqArith, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hk0Aux h
    linarith [logNonneg_3 M]
  have monicAux_38 : normFinrank M ≤ ((2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := depAux_145 F T s (2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ :=
    hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBound_4, fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittField p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => wittVectorEq_57 (hOverEqArith.dep l').1 (hOverEqArith.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hY0Aux : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqArith.zero] at h
    simpa using h
  have hRelGtEq := relGt_4 L hH (iccMembership_7 hτ hIdealEqBy hV) ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hDifferentiableOnEqPullIff hCardEqLeAddRight
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqArith (20 * T.k ^ 4) (by omega) r hr
  have hdpCore := iccMembership_7 hτ hIdealEqBy hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ normFinrank (y r.z f.ϖ) / J * f.g ∧ normFinrank (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Core := hdpCore f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Core.1 h2'.1, ?_⟩
    have := mul_le_mul h1Core.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4) : ℝ) * relDep_2 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := WinWt.sumCond_2 r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamilyCore.comparisonConstantCore (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.AllDegreesForm.KeepKeep
end
end

/- P.M11723 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open NumberField Module MvPolynomial HomogSquarefreeCond HomogSquarefreeCond.MonicCond
/-- 按指数向量展开二元三次式 XY(X−Y)，只余两个单项式。 -/
private lemma mvPolyEqMonomial_5 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]
/-- 系数只取零或正负一，所有嵌入的绝对值均不超过一。 -/
private lemma houseLeExp_6 {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mvPolyEqMonomial_5, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]
/-- 以整数环元素之比表示 x，代入三次式并消去高度系数。 -/
theorem cubicSpecialization {e₀ n B : ℕ} (hform : NumberFieldMvPolyCond_15 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    NumberFieldAbcStatementCond_2 (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have hb0Aux : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0Aux
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (degreeErrorBounds e₀ F).2.2.2.2 B
  have hN := abcStatementNonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : AbcStatement.ht ((a : F) / b) < degreeError e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefreeMvPoly_2 F
  have htRank : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, hb0Aux, sub_eq_zero, hab]
  have key := hform F _ 0 hhom hsq le_rfl houseLeExp_6 a b hb0Aux htRank (by simpa using hlt)
  have hradAux := mulLeAbcStatement a b ha0 hb0Aux hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have hmainA : AbcStatement.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcStatement.logarithmicRadical ((a : F) / b) := calc
    AbcStatement.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcStatement.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans hradAux) (by positivity)
  linarith
/-- 取指数级数的第 B 项，得到对数幂的阶乘上界。 -/
private lemma logLeFactorial (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith
/-- 以判别式控制域次数，再用阶乘界吸收对数幂。 -/
theorem degreeErrorLeDiscriminant (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    degreeError e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  set L : ℝ := Real.log |(discr F : ℝ)| with logAux_181
  have hd1Core : (1 : ℝ) ≤ d := by
    rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have algebraMapAux_150 : d ≤ 2 * (1 + L) := finrankLeLog_2 F
  have hpowA := logLeFactorial e₀ hd1Core
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold degreeError logRootDiscriminant
  rw [← hSubEqD, ← logAux_181]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg hd1Core])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring
/-- 参数为正时，常数族的值至少为一。 -/
theorem oneBound_192 {n : ℕ} (hn : 0 < n) : 1 ≤ maxConstantFamily n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.WidthExpThry.max5; omega) 2)
variable (slope : OrderReduction)
include slope
/-- 逐步放大指标，把降阶条件代入基数估计。 -/
theorem leSelfPowTwoNeZeroGt {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    NumberFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) (maxConstantFamily n) n a (towerConstantsMax_2 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  transLeHBGt (oneBound_192 hn) hnormValuePos hn hna
    (constantHGt (oneBound_192 hn) huFractionalIdeal hn h₃
      (ConstTuple.AtomDep.Over.letITransLeGt hn (sq h₃) (cardCond_16 slope (sq (sq h₃)))))
/-- 利用首项和系数界，将基数估计转为二元齐次式的不等式。 -/
theorem expAux_63 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    NumberFieldMvPolyCond_15 q (1 / (t + 1)) (maxConstantFamily (maxMaxCandidateOrder q t)) (expFactorialFactorial_3 q t) :=
  unfoldLeRfl (oneBound_192 (Nat.succ_pos _))
      (FpDual.Data.hcoefHleadHcoeffHnorm hnormValuePos huFractionalIdeal)
    _ _ _ _ q t hq (factorialAux_40 q)
    (leSelfPowTwoNeZeroGt slope (Nat.succ_pos _) (le_max_right _ _))
/-- 令次数为三并把参数增加一，得到所需的根基系数。 -/
theorem expSlope (t : ℕ) : NumberFieldAbcStatementCond_2 (1 / (t + 1)) (expFactorialFactorial_2 t) (expFactorial t) :=
  cubicSpecialization (expAux_63 slope le_rfl (t + 1))
/-- 用阶乘估计把误差改写为仅依赖判别式的上界。 -/
theorem expSlopeSlope : RelativeInequality expFactorialFactorial :=
  fun t _ F _ _ _ x h0 h1 =>
  (expSlope slope t F x h0 h1).trans (add_le_add le_rfl (degreeErrorLeDiscriminant _ _ F))
end Arithmetic.AllDegreesForm.KeepKeep
end
end
namespace Arithmetic.AllDegreesForm.KeepKeep
open E E.LamStmt modularCard HomogSquarefreeCond HomogSquarefreeCond.MonicCond NumberField
open AbcStatement (tower)
open SubIffFamCond_2 (belowAux_4 belowAux_7)
open TowerConstsAux (belowAux_3)
/-- 把常数族中的因子分别放大到二的幂，再相加指数。 -/
theorem powBoundAux_146 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : maxConstantFamily n ≤ 2 ^ (3 * x + 56) :=
  calc maxConstantFamily n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AbcPoly.maxLePow2 h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring
/-- 把中间的多项式因子吸收到较大的指数中。 -/
theorem belowAux_17 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : BelowA 0 (2 * x + 100) 0 k) : BelowA 0 (36 * x + 460) 0 (towerConstantsMax_2 n a k) := by
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold towerConstantsMax_2 arithAllDegreesForm_9 TowerConstsAux.ar16 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : BelowA 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : BelowA 0 (9 * x + 145) 0 (RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    belowAux_4 (belowAux_3
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @belowBelow 0 (9 * x + 145) (by omega)
  have h2 : BelowA 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCond_2.belowConstantFamily (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowAux_4 (belowAux_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisA
  have m := ((belowAux_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((belowAux_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowAux_4 (belowAux_3 Q (powBoundAux_146 h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @belowBelow 0 (36 * x + 420) (by omega) 1
  have A := belowAux_4 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := belowAux_4 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact belowAux_4 ((A'.mul (((A.mul (((M.add u).mul (belowAux_4 T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)
/-- 令尺度为 1488(t+2)，同时估计次数指数和乘法常数。 -/
theorem belowBound {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    expFactorialFactorial_2 t ≤ 2 ^ (3 * l + 83) ∧ BelowA 0 (36 * l + 784) 10 (expFactorial t) := by
  have mvPolySubring : arithMonicCond 3 = 61 := rfl
  have el : cardMaxCandidateOrder 61 3 (t + 1) = l := by rw [cardMaxCandidateOrder, ← hl]; ring
  have hr₂ : 2 * maxCandidateOrder 3 (t + 1) ≤ l := by rw [maxCandidateOrder]; omega
  have hy : 20 ≤ l := by omega
  rw [expFactorialFactorial_2, expFactorial, expFactorialFactorial_3, maxMaxCandidateOrder_2, maxMaxCandidateOrder, FpDual.factorialAux_48, FpDual.maxCandidateOrder_2,
      FpDual.arithAllDegreesForm_5, arithAbelianHeights_8, mvPolySubring, el]
  clear hl el
  generalize maxCandidateOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n₁ := @belowBelow 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, BelowA 0 l c x → c ≤ 60 → BelowA 0 (2 * l + 60) 0 x :=
      fun h hc => belowAux_4 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 hr
  have m0 : 2 * sizeDepthFactorial 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [sizeDepthFactorial, arithMonicCond_2, pow_succ]
    omega
  have M : BelowA 0 l 11 (sizeDepthFactorial 3 l + 1) := (belowAux (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * sizeDepthFactorial 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : BelowA 0 (2 * l + 60) 0 (arithMonicCond_5 3 l) := belowAux_4 (belowAux_3
    ((((n₀ 2).mul (T.mul (L.add (n₀ (arithMonicCond_3 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : BelowA 0 l 13 (submMaxBeta_2 3 (sizeDepthFactorial 3 l)) := (n₀ (4 * 3)).mul M
  have A : BelowA 0 l 20 (submMaxBeta 3 61 l (sizeDepthFactorial 3 l)) :=
      (P.mul (T.mul (L.lam2 (Nat.sub_le _ _)))).mono (by decide)
  have C : BelowA 0 l 22 (submMaxBeta_4 61 l (sizeDepthFactorial 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : BelowA 0 (2 * l + 60) 20 (cardAux 1 3 r 61 l (sizeDepthFactorial 3 l) (arithMonicCond_5 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : sizeDepthFactorial 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (sizeDepthFactorial 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, BelowA 0 l c x → c ≤ 60 → BelowA 0 (36 * l + 784) 0 x :=
      fun h hc => belowAux_4 h (by omega)
  have B := belowAux_4 (belowAux_17 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (belowAux_4 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(powBoundAux_146 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩
/-- 用指数的单调性把次数指数放宽到显式上界。 -/
theorem powBoundAux_735 (t : ℕ) : expFactorialFactorial_2 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (belowBound rfl).1 (Nat.pow_le_pow_right two_pos (by omega))
/-- 按幂塔参数的单调性放大乘法常数。 -/
theorem towerBoundAux_19 (t : ℕ) : expFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (belowBound rfl).2 (monotoneTower 2 (by omega))
/-- 先用幂控制阶乘，再将常数的乘积吸收到二层幂塔。 -/
theorem towerBoundAux_20 (t : ℕ) : expFactorialFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := belowBound (t := t) rfl
  have E' : BelowA 0 (36 * (1488 * (t + 2)) + 784) 0 (expFactorialFactorial_2 t).factorial := belowAux_4
    ((belowAux_3 (belowAux_7 E le_rfl) E).lam2 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((belowBelow (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (monotoneTower 2 (by omega))
/-- 保持根基系数不变，依次放大误差项的乘法常数和次数指数。 -/
theorem slopeOneBound (slope : OrderReduction) (t : ℕ) :
    NumberFieldAbcStatementCond_2 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (expSlope slope t F x h0 h1).trans (add_le_add le_rfl
    (((degreeErrorBounds _ F).2.1 _ _ (towerBoundAux_19 t)).trans ?_))
  exact (degreeErrorBounds _ F).2.2.2.1 _ _ (powBoundAux_735 t)
/-- 利用对数判别式非负，将相对形式的常数放大到幂塔界。 -/
theorem relativeOfReduction (slope : OrderReduction) :
    RelativeInequality fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (expSlopeSlope slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (towerBoundAux_20 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))
end Arithmetic.AllDegreesForm.KeepKeep
end

/- P.M86846 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 由monoAnd推出finishAux。 -/
theorem evalEqPow : SchemeBranchSmoothCurveIntegralData where
  finishAux := monoAnd
  arithAllDegreesForm_7 := logNonnegMulBound
  transfer := oneBoundBoundedDegree
  finishAux_9 := sumBound_35
  finishAux_4 := contMatrix
  finishAux_3 := arithCont
  finishAux_6 := arithPos_3
  finishAux_10 := isProbabilityMeasureUnfold
  finishAux_12 := hyHR
  finishAux_15 := hgoodHterm
  finishAux_8 := bGtRed
  finishAux_11 := topBot_6
  finishAux_2 := arithRep
  finishAux_17 := locFix
  heightTransferHlocMon := subgroupEquivArith
  finishAux_7 := haBGt
  midpoint := leTransSubNonneg
  finishAux_5 := hZMatrixCond
  finishAux_13 := triDistTriangle
  finishAux_14 := hzDivLeIff
  finishAux_16 := bGtCont
/-- 由repLoc推出BirationalData。 -/
theorem filter2 : BirationalData where
  finish := repLoc
  liouvilleAux_54 := aevalIffMono
  liouvilleAux_50 := transferFinish
  liouvilleAux_65 := housePoint
  liouvilleAux_70 := cardCond_10
  liouvilleAux_47 := finishHlift
  liouvilleAux_53 := basisFinrank_2
  codeEquivFin := mvPolyHo
  liouvilleAux_68 := matrixMulApply_4
  swapAt := isUnitCastMul
  liouvilleAux_58 := pointOrder
  hflatCharZero := topBot_8
  liouvilleAux_66 := topBot_11
  liouvilleAux_69 := houseMove_2
  liouvilleAux_31 := lawClose
  hMap_30 := housePoint_2
  liouvilleAux_64 := houseMove
  liouvilleAux_51 := sumBoundUnfold
  liouvilleAux_55 := houseBasic
  liouvilleAux_61 := leTransSize
  liouvilleAux_46 := valueNonnegLeTrans
  liouvilleAux_62 := sizeCastNonneg
  liouvilleAux_60 := sizeAux_8
  liouvilleAux_56 := hcardPowBound
  arithCond := transferAux
  liouvilleAux_2 := transferPoint
  liouvilleAux_6 := depInt
  liouvilleAux_26 := hzeroHrows
  liouvilleAux_9 := depMatrixDep
  liouvilleAux_5 := submCard_6
  liouvilleAux_3 := hyHi
  liouvilleAux_13 := varArithHComp
  liouvilleAux_45 := hsizeHcard_2
  liouvilleAux_29 := fibreHframe
  liouvilleAux_17 := varArithVar
  liouvilleAux_67 := transferArith
  exMatDiagonal := hsizeHcard
  upperBound := hdistLog
  linearIndependentFintypeCardLe := hxSub
  liouvilleAux := depAux_33
  liouvilleAux_38 := depDepEq_2
  liouvilleAux_4 := depPderivGt
  liouvilleAux_12 := depInjective
  liouvilleAux_41 := varArithDep_6
  pointRep := varArithDep_2
  liouvilleAux_14 := depHshape
  liouvilleAux_15 := depLoc
  liouvilleAux_11 := varArithDep_4
  denDom := midpointGram
  liouvilleAux_16 := varArithLattice
  liouvilleAux_40 := depUnfold
  liouvilleAux_42 := depOneLt
  liouvilleAux_36 := depHComp
  liouvilleAux_34 := varArithDep_3
  liouvilleAux_39 := depLeTrans
  liouvilleAux_37 := varArithDep
  liouvilleAux_32 := hframeDep
  liouvilleAux_19 := depMvPoly
  liouvilleAux_33 := varArithDep_7
  liouvilleAux_22 := hKDep
  liouvilleAux_20 := depVar
  liouvilleAux_35 := varArithDep_9
  liouvilleAux_8 := boxOps
  liouvilleAux_7 := depSubgroupEquiv
  liouvilleAux_10 := fixDep
  liouvilleAux_21 := depMatrix_3
  corner := depMatrix_2
  liouvilleAux_23 := depBGt
  liouvilleAux_27 := varArithDep_5
  congruence := varArithDep_8
  liouville := cornerDep
  reduction := varArithHouse
  liouvilleAux_28 := cardLtOfLtOfLe
  othersAux := oneLtOnePos
  liouvilleAux_24 := hshapeEquivFin
  liouvilleAux_25 := depZMod
  liouvilleAux_43 := congruenceLiouville
  liouvilleAux_52 := transLeArith
  liouvilleAux_18 := depthSize_2
  liouvilleAux_30 := hQPowLePowLeft
  liouvilleAux_57 := hcardPar
  liouvilleAux_63 := dsimpPar
  liouvilleAux_49 := hcountPar
  liouvilleAux_48 := hcardPar_2
  liouvilleAux_59 := parAux_8
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end

/- P.M10358 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm
/-- 由topBot_15推出PrimeNeZeroCond_28。 -/
theorem topBotLimRule : PrimeNeZeroCond_28 :=
  FibreTransport.SaturatedFil.topBot_15 FibreTransport.SaturatedFil.topBot_12 FibreTransport.SaturatedFil.topBot_16
    FibreTransport.SaturatedFil.topBot_14 FibreTransport.SaturatedFil.topBot_13 FibreTransport.SaturatedFil.topBot_10
        FibreTransport.SaturatedFil.limRule_4
    FibreTransport.SaturatedFil.limAux_2 FibreTransport.huToFinset
end Arithmetic.AllDegreesForm
end

/- P.M57077 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由lamOdd_2推出PrimeNeZeroCond_72。 -/
theorem hcongMatrixLamHZ : PrimeNeZeroCond_72 :=
  lamOdd_2 hyPos hcongMatrix matrixWittVector_3 huToFinset nilEventually
      limEpsilon limOutWord
    fixLineLamHa lamHZ lamCond_2 gramNormalLimRule limRule_3 lamCond_4 lamHZ_3
        lamFull_2 topBotLimRule
    hunitDistKeyMatrix torAux_2
/-- 由coreExpBound推出PrimeNeZeroCond_68。 -/
theorem arithAllDegreesForm_15 : PrimeNeZeroCond_68 := coreExpBound hcongMatrixLamHZ
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M30189 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm.BddDegA
open APF
/-- 综合高斯几何、素数处的像估计与整数环生成元界，得到降阶条件。 -/
theorem numberFieldReduction : KeepKeep.OrderReduction := fun F _ _ T s m J hyp one hJA =>
  BigOperatorsLam.BddDegA.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempbinModel))
      BigOperatorsLam.BddDegA.frobBGtSubAnti
    ColumnAxioms.measureBox
    (primeLift arithAllDegreesForm_13 linearMapCharpolyMonic) finrankFinrankPos_4 dualValue
        (arithAllDegreesForm_16 FibreTransport.arithAllDegreesForm_15)
    BigOperatorsLam.BddDegA.evalEqPow BigOperatorsLam.BddDegA.filter2 F T s m J hyp one
        (by rwa [BigOperatorsLam.BddDegA.logFinrank_9, add_comm])
/-- 代入降阶条件，展开误差项并交换两项次序，分离判别式与次数。 -/
theorem inequalityFixedDegree : InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have := KeepKeep.slopeOneBound numberFieldReduction t F x h₀ h₁
  rwa [KeepKeep.degreeError, add_comm _ (logRootDiscriminant F)] at this
/-- 改用相对形式，系数仍由同一座二层幂塔控制。 -/
theorem relativeBound : RelativeInequality fun t => AbcStatement.tower 2 (2 ^ 16 * (t + 2)) :=
  KeepKeep.relativeOfReduction numberFieldReduction
/-- 利用指数增长吸收线性因子，换成三层幂塔界。 -/
theorem coarseBound : CoarseInequality := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : AbcStatement.tower 2 (2 ^ 16 * (t + 2)) ≤ AbcStatement.tower 3 (2 ^ 13 * (t + 2)) :=
    E.LamStmt.monotoneTower 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ AbcStatement.tower 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (KeepKeep.slopeOneBound numberFieldReduction t F x h₀ h₁).trans (add_le_add le_rfl
    (((KeepKeep.degreeErrorBounds _ F).2.1 _ _ C).trans ((KeepKeep.degreeErrorBounds _ F).2.2.2.1 _ _ e)))
  rwa [KeepKeep.degreeError, add_comm _ (logRootDiscriminant F)] at this
end Arithmetic.AllDegreesForm.BddDegA
end

/- 为斜率一界保留原文献引用的两个公开名称。 -/
namespace w439130.w906888
/-- 由数域中的消失阶估计推出斜率一的高度界。 -/
theorem v033979.w205976 (slope : Arithmetic.AllDegreesForm.KeepKeep.OrderReduction) (t : ℕ) :
    Arithmetic.AllDegreesForm.KeepKeep.NumberFieldAbcStatementCond_2 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (AbcStatement.tower 2 (2 ^ 16 * (t + 2))) :=
  Arithmetic.AllDegreesForm.KeepKeep.slopeOneBound slope t
/-- 汇集各处估计，验证数域所需的消失阶假设。 -/
theorem v992012.w282740 : Arithmetic.AllDegreesForm.KeepKeep.OrderReduction :=
  Arithmetic.AllDegreesForm.BddDegA.numberFieldReduction
/-- 显式分离次数与判别式的估计。 -/
theorem v992012.w737428 : Arithmetic.AllDegreesForm.BddDegA.InequalityFixedDegree :=
  Arithmetic.AllDegreesForm.BddDegA.inequalityFixedDegree
end w439130.w906888
