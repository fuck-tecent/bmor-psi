import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds3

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

/- P.M77259 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
/-- 由w'推出MaxCond_10。 -/
theorem maxCond_3 : MaxCond_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩
/-- 由线性关系推出MaxCond_15。 -/
theorem maxCond_6 : MaxCond_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)
/-- 由线性关系推出MaxCond_14。 -/
theorem maxCond : MaxCond_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  have hQ1Aux : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Aux h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
/-- 借助单调性证明CardCondCond_17。 -/
theorem absPowMulComm : CardCondCond_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le
/-- 由线性关系推出CardCond_41。 -/
theorem cardCond_27 : CardCond_41 := by
  intro Q x w hQ hx
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmAux : w ≤ m + m := by omega
  have isMaxAux12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Aux hwmAux
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaxAux12
/-- 用归纳法证明和式的上界。 -/
theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
/-- 由线性关系推出CardCond_34。 -/
theorem cardCond_32 : CardCond_34 := by
  intro Q k hQ
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr
/-- 由线性关系推出CardCond_32。 -/
theorem cardCond_30 : CardCond_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]
end Arithmetic.E.PairUpper
end
end

/- P.M03349 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
noncomputable section
namespace Arithmetic.E
open APF
/-- 由maxCond_3推出MaxCondCardCondCond。 -/
theorem arithAux_83 : MaxCondCardCondCond :=
  ⟨PairUpper.maxCond_3, PairUpper.maxCond_6, PairUpper.maxCond, PairUpper.absPowMulComm, PairUpper.cardCond_27, PairUpper.cardCond_32, PairUpper.cardCond_30,
      PairUpper.primesCond_2,
    PairUpper.hBHq, PairUpper.primesCard, PairUpper.cardTransLt, PairUpper.arithAux_110, PairUpper.filterLeDivIff,
        PairUpper.filterPrimes_3,
    PairUpper.powBoundCastNonneg⟩
end Arithmetic.E
end
end

/- P.M52570 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 要求E1Core等条件同时成立。 -/
def LieSubringCond_4 : Prop :=
  E1Core ∧ EuPl ∧ SubDegCond ∧ uniformPointsIffValRing ∧ lieAux ∧ PrimesLogCond ∧ AlgebraicNumbersIsCMCond ∧ R1A ∧ R2Core ∧ sr28 ∧ NumberFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
/-- 由hvAux推出该结论。 -/
theorem resAux_14 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd =>
    h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
/-- 由w1A推出LieSubringCond_4。 -/
theorem expPeriodRes (e1 : E1Core) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : lieAux) (isHomogeneousEqSum : PrimesLogCond) (prodEqMul : LieSubringCond)
    (r1 : R1A)
    (r2 : CoefficientNormFamCond) (oneLtValuation : NumberFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_4 :=
  have w := w1A i1A
  have n := evalEqOne oneLtValuation fldNorm
  have m := prodEqMul mk i1A w
  have r := r2 r1
  ⟨e1, e2, i1A, w, mk, isHomogeneousEqSum, m, r1, r, expPeriod r m, oneLtValuation, fldNorm, n, resAux_14 n⟩
end Arithmetic.E.BoundCond
end
end
end

/- P.M03897 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 由expPeriodRes推出LieSubringCond_4。 -/
theorem hUSupAtomDeg : LieSubringCond_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg
      logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed
        leTotalAbsSubComm
    lawSqrt lawSqrt_2
end Arithmetic.E.BoundCond
end
end

/- P.M42999 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
namespace Arithmetic.E.ValMvP
/-- 由postCarrier_2推出PostCarrier。 -/
theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundCondLogRel
      unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCond
        submonoidAux_19
    submHN_3
end Arithmetic.E.ValMvP
end

/- P.M36672 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
namespace NumberFieldInfinitePlaceCond_10
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 改写后证明Ideal.span不等。 -/
theorem idealNeBot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩
/-- 改写后证明绝对范数的上界。 -/
theorem idealStrictBound_2 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := idealNeBot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h
/-- 由2推出Ideal.span非零。 -/
theorem idealNeZero_5 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (idealNeBot hb)
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqIdeal (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl
/-- 由线性关系推出对数恒等式。 -/
theorem infinitePlaceEqIdeal (hP : Arithmetic.HomogSquarefreeCond.NumberFieldFinrankCond_40) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (idealStrictBound_2 hb)]
/-- 改写后证明a₁等条件同时成立。 -/
theorem mulEq_747 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (idealNeZero_5 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩
end NumberFieldInfinitePlaceCond_10
open NumberFieldInfinitePlaceCond_10 in
/-- 由多项式不等式推出该结论。 -/
theorem infinitePlaceMax (hB : NumberFieldFractionalIdealCond) (hP : Arithmetic.HomogSquarefreeCond.NumberFieldFinrankCond_40) (hC : NumberFieldLogCond_3) :
    NumberFieldInfinitePlaceCond_10 := by
  intro F _ _ a b hb
  have hμ : 0 < finrankExp F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (idealNeZero_5 hb)) (fun w => Real.exp_pos _)
    (by rw [fractionalIdealEqIdeal, infinitePlaceEqIdeal hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mulEq_747 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hHbounds : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have evalEqNatDegree : ∀ w : InfinitePlace F, Real.exp
      (AbcStatement.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← evalEqNatDegree w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdivAux : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hHbounds, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hHbounds
    rw [hdivAux] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logAux_25 F + AbcStatement.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logAux_25 F + AbcStatement.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logAux_25]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logAux_25 F + AbcStatement.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors
section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 由hpos推出对数的上界。 -/
private theorem logBound_258 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ localHeight x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((houseBound w _).trans (le_max_right _ _))
/-- 逐步推得localHeight的上界。 -/
private theorem lBound_17 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : localHeight x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold localHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L
/-- 改写后证明Algebra.norm恒等式。 -/
private theorem normInfinitePlace (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl
/-- 改写后证明对数恒等式。 -/
private theorem infinitePlaceEqLog {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [normInfinitePlace, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
end primeAlgebraicNumbers
/-- 清分母后证明NumberFieldLogCond_6。 -/
theorem hrLog (hB : NumberFieldFractionalIdealCond) (hC : NumberFieldLogCond_3) (hL : NumberFieldNormFinrankCond) :
    NumberFieldLogCond_6 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, coeffFinsupp_4, -, -, -⟩ := hC F
  obtain ⟨hA0Core, hAle, -, -, hLogEqBy_106⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < finrankExp F := by linarith
  have hℓ : logAux_25 F = Real.log 3 + Real.log (finrankExp F) := by
    unfold logAux_25
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogEq_23 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  have hLogEq_5 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hValueNonneg_25 : 0 ≤ logAux_25 F := by linarith
  set A := normFinrank y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have hrgCore : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
      infinitePlaceEqLog hy, hLogEqBy_106, hm, sub_self, zero_div]
  have hprodA : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [hprodA, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, finrankExp F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * finrankExp F * Real.exp (g w) at hb
  have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
  have hValuationEq_13 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using hValuationEq_13 finsuppStrictBd
  have hLogBound_62 : ∀ w : InfinitePlace F, Real.log (finrankExp F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logAux_25 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logAux_25, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (hValuationEq_13 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * finrankExp F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult), ← hprodA,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * finrankExp F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have hMulEq_44 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [hMulEq_44] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws finsuppStrictBd
  have hValueNonneg_2 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have logAux_155 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logAux_25 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logAux_25 F = Real.log (3 * finrankExp F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, lBound_17 hs0 (by linarith) logAux_155, ?_, ?_⟩
  ·
    have filter54 : β ≠ 0 := by exact_mod_cast hβ'
    have hL0Aux : 0 ≤ logAux_25 F + (localHeight y - A) / r := add_nonneg hValueNonneg_25 (div_nonneg (by linarith) hr'.le)
    have h := lBound_17 filter54 hL0Aux fun w => by
      have h1 : g w ≤ (localHeight y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [logBound_258 hy w]) hr'.le
      linarith [(hLogBound_62 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have hPowNeMulNeZero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hValueNonneg_2)
    refine lBound_17 hPowNeMulNeZero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hInfinitePlaceEq_3 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hInfinitePlaceEq_3.ne' (hValuationEq_13 w).ne']
    have hValuationEqNeZero : Real.log (w (ζ : F)) ≤ 2 * logAux_25 F - Real.log (finrankExp F) - g w := by
      linarith [logAux_155 w, (hLogBound_62 w).1]
    have h3 := mul_le_mul_of_nonneg_left hValuationEqNeZero hr'.le
    rw [mul_sub, mul_sub, hrgCore w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogEq_23]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
/-- 由线性关系推出幂的上界。 -/
private lemma powBoundAux_446 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2Aux : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLePow_68 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diffExp : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (powBoundAux_446 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6Aux : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem castNonnegHr (hC : NumberFieldLogCond_3) (hL : NumberFieldNormFinrankCond) : NumberFieldMvPolyCond_60 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hOLeH R
  obtain ⟨hD, hμ, hByEq_30, hΛ, hLamEq_4⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0Aux : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hlength : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogEqBy_124 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1Core : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogEqBy_23 : 1 + Real.log (finrank ℚ F) ≤ logFinrank_3 F := by
      unfold logFinrank_3
      linarith
    exact (hLamEq_4 q).trans (mul_le_mul_of_nonneg_right hLogEqBy_23 (by linarith))
  have hE := logLePow_68 hr hH hΛ hByEq_30 hLogEqBy_124
  have ho : logFinrank_7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + logFinrank_3 F) := rfl
  rw [← ho] at hE
  have hLogEqMulNonneg_20 : 0 ≤ (q : ℝ) * logAux_25 F := mul_nonneg hq hℓ
  have hMeasurePrimeEqMulNonneg : 0 ≤ (r : ℝ) * logAux_25 F := mul_nonneg (by linarith) hℓ
  have hLogEqMulNonneg_18 : 0 ≤ (r : ℝ) ^ 4 * logAux_25 F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0Aux
  have hONonneg_2 : 0 ≤ logFinrank_7 q r F H := by linarith
  have listHeightLog : 0 ≤ h := hONonneg_2.trans hOLeH
  have coeffAux_59 : 0 ≤ (q : ℝ) * h := mul_nonneg hq listHeightLog
  have hQMembership_3 : 0 ≤ (q : ℝ) * logFinrank_7 q r F H := mul_nonneg hq hONonneg_2
  have hLe_64 : 0 ≤ (K : ℝ) * h := mul_nonneg hK listHeightLog
  have depAux_136 : 0 ≤ (K : ℝ) * logFinrank_7 q r F H := mul_nonneg hK hONonneg_2
  obtain ⟨hA0Core, hMatrixEqRhs, -⟩ := hL F (evalInl j G z) (evalInl j G z) R.iffBasicOpen R.iffBasicOpen
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6Aux, h8Aux, h9Aux, hu⟩ := R.sizes
  have hφ := R.hInlBound
  have hIsRootEqMemRoots : localHeight (z (.inl 2)) ≤ r * localHeight (z (.inl 2)) :=
    le_mul_of_one_le_left (valueNonneg_7 _) (by linarith)
  have isPrimeMemOrMem : localHeight (z (.inl 0)) ≤ h + logFinrank_7 q r F H := by linarith
  have infinitePlaceAux_44 : (K : ℝ) * localHeight (z (.inl 0)) ≤ K * (h + logFinrank_7 q r F H) :=
      mul_le_mul_of_nonneg_left isPrimeMemOrMem hK
  have hAbvEq : h - logFinrank_7 q r F H ≤ normFinrank (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - logFinrank_7 q r F H) ≤ K * normFinrank (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left hAbvEq hK
  have hLogEqMulLeMulOfNonnegLeft_4 : (r : ℝ) * localHeight s₀ ≤ r * (2 * logAux_25 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0A : localHeight (z (.inl 0)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b1A : localHeight (z (.inl 1)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b2A : localHeight (z (.inl 2)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b3A : localHeight (z (.inl 3)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phi2 : localHeight (z (.inl 7)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have b4A : localHeight (z (.inl 4)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have ptLePow : localHeight (z (.inl 5)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have phiA : localHeight (z (.inl 6)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have aclA : localHeight (z (.inl 8)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  have reindexFromBlocks : localHeight (z (.inl 9)) ≤ (K + q + 1) * (h + logFinrank_7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨hA0Core, by linarith⟩, ⟨isPrimeMemOrMem, by linarith, hAbvEq⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.mvP4], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0A, b1A, b2A, b3A, b4A, ptLePow, phiA, phi2, aclA, reindexFromBlocks]
  · linarith [hu i]
end Arithmetic.AllDegreesForm.FpDual.Data
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open Arithmetic.AllDegreesForm
/-- 由hcoefHlead推出该结论。 -/
theorem hcoefHleadHcoeffHnorm (hBECore : NumberFieldFractionalIdealCond) (hSR : NumberFieldInfinitePlaceCond) : NumberFieldMvPolyCond_14 :=
  arithAllDegreesForm_38 (finrankFinrankPos_13 finrankBoundValueNonneg)
    (hcoefHlead finrankBoundValueNonneg finrankFinrankPos_5
      (hcoeffHnorm_2 (infinitePlaceMax hBECore (Arithmetic.HomogSquarefreeCond.hySumAddDistrib Arithmetic.F.finrankCastPos_2) finrankBoundValueNonneg)
          finrankBoundValueNonneg
        Arithmetic.HomogSquarefreeCond.finrankSmall Arithmetic.HomogSquarefreeCond.arithAux_47 Arithmetic.HomogSquarefreeCond.castNonnegCoefficientNorm
        Arithmetic.HomogSquarefreeCond.maxHouse_2 Arithmetic.HomogSquarefreeCond.idealSpan_10
            Arithmetic.HomogSquarefreeCond.unfoldFinsumCongr
        (Arithmetic.HomogSquarefreeCond.unfoldMaxEq Arithmetic.HomogSquarefreeCond.arithAux_47))
      (hrLog hBECore finrankBoundValueNonneg finrankFinrankPos_5)
          (arithAux_133 hBECore Arithmetic.F.primeFactorsFactorization finrankBoundValueNonneg finrankFinrankPos_5)
      (logBoundLeMaxLeft hSR finrankBoundValueNonneg) (hnormFractionalIdeal hBECore hSR finrankBoundValueNonneg))
    (castNonnegHr finrankBoundValueNonneg finrankFinrankPos_5)
end Arithmetic.AllDegreesForm.FpDual.Data
end
end

/- P.M69619 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submAux_143 submMaxBeta submAux_99 totalDegreeNatDegree submAux_77 submMaxBeta_2 cardAux inlAux_4)
open Arithmetic.HomogSquarefreeCond.AlgA (cardAux_10)
open Arithmetic.HomogSquarefreeCond.AlgA.ArithCondCond_3 (qMemDep xMemMul depBound depMembership_4
  xMemArith finrankBound_10)
/-- 化简后证明inlAux_4恒等式。 -/
private theorem betaEq (q r s l m κ : ℕ) (τ : IhCases r → ℝ) :
    inlAux_4 1 q r s l m κ (τ ∘ elimInl r) 0 =
      (submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ IhCases.beta := by
  simp only [inlAux_4, Arithmetic.HomogSquarefreeCond.maxBeta, maxBeta, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl
/-- 由线性关系推出该结论。 -/
theorem finrankBoundLeRfl : PrimeLocalResolutionDataCond := by
  intro hIso mulPos_21 mulPos_20 inverseAux_4 hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ hEq34 τ hτ
  obtain ⟨-, hS2, -⟩ := finrankBound_10 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseAux_4 q s l m κ r k hq hr hl hk p
      (ResGeo.PFC p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEq34
  have hc : 16 * cardAux_10 q r s l m κ ≤ cardAux 1 q r s l m κ := by unfold cardAux_10; omega
  have hTotalLePow : (4 * cardAux_10 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * cardAux_10 q r s l m κ ≤ k by omega)
  have hN : (2 * cardAux_10 q r s l m κ : ℝ) + submAux_99 r s l m + κ ≤
      ((cardAux 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * cardAux_10 q r s l m κ + submAux_99 r s l m + κ ≤
        cardAux 1 q r s l m κ / 2 by omega)
  have hEvalGtElim : ∀ j, Pt j ∈ submSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, valuationAux_91, hlead⟩ := h2 j
    refine xMemArith (j := 0) (γ := inlAux_4 1 q r s l m κ (τ ∘ elimInl r))
      (qMemDep hd (by linarith)) ?_ fun _ => xMemMul le_sup_left (depBound hTotalLePow) hlead
    rw [betaEq]
    exact valuationAux_91 τ hτ
  have hy : grpOver p (arithAux_2 r m) (ResGeo.PFC p) (X IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) =
      grpOver_2 p (ResGeo.PFC p) r m IhCases.polynomialMvPoly_4 ^ submMaxBeta q s l m *
        grpOver p (arithAux_2 r m) (ResGeo.PFC p) (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * Pt j * A j)]
  refine add_mem (xMemMul le_sup_right (depBound (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * Pt j * A j =
    Pt j * (grpOver_2 p (ResGeo.PFC p) r m IhCases.beta ^ submAux_99 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hEvalGtElim j))
    (qMemDep (mulDep (powDep (depMembership_4 m IhCases.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open MvPolynomial Arithmetic.AllDegreesForm.FpDual
namespace MvPolyHomogCond_29
/-- 用归纳法证明求值恒等式。 -/
theorem renameEqAeval_4 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEq_3 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.polynomialMvPoly_4 = IhCases.polynomialMvPoly_4 := rfl
/-- 由定义得赋值恒等式。 -/
theorem elimInlEq_2 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.valuationEqSubring = IhCases.valuationEqSubring := rfl
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEqInlInr_2 (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.inlInr_9 = IhCases.inlInr_9 := rfl
/-- 由定义得elimInl恒等式。 -/
theorem elimInlEqInlInr (r : ℕ) : elimInl r HomogSquarefreeCond.IhCases.inlInr_12 = IhCases.inlInr_12 := rfl
end MvPolyHomogCond_29
open MvPolyHomogCond_29 in
/-- 逐点验证MvPolyHomogCond_29。 -/
theorem arithAlg_2 : MvPolyHomogCond_29 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic.HomogSquarefreeCond.AlgA.mvPolyTotalDegreeNeg K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => elimInl r y.1) Q₁, rename (fun y => elimInl r y.1) Q₂,
    rename (fun y => elimInl r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : HomogSquarefreeCond.IhCases r × Fin 1 => elimInl r y.1)) hQ
  simp only [Arithmetic.HomogSquarefreeCond.AlgA.mvPolyAux_63, Arithmetic.HomogSquarefreeCond.AlgA.mvPolyAux_157, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, renameEqAeval_4, elimInlEq_3, elimInlEq_2, elimInlEqInlInr_2,
    elimInlEqInlInr] at hR
  have hvAux : (fun i => rename (fun y : HomogSquarefreeCond.IhCases r × Fin 1 => elimInl r y.1)
      (![X (HomogSquarefreeCond.IhCases.polynomialMvPoly_4, 0), X (HomogSquarefreeCond.IhCases.valuationEqSubring, 0)] i)) =
      ![(X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring] := by
    funext i
    fin_cases i <;> simp [elimInlEq_3, elimInlEq_2]
  rw [hvAux] at hR
  exact hR
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submMaxBeta cardAux submMaxBeta_3 submMaxBeta_5 submMaxBeta_2)
open Arithmetic.HomogSquarefreeCond.AlgA (residualPow)
namespace CardPrimeCond_9
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_3 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (IhCases r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : grpOver p (arithAux_2 r m) K f ∈ smDep p (arithAux_2 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_14 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (psIdl K (arithAux_2 r m))}
    {x f : MvPolynomial (IhCases r) K} {n : ℕ} (hx : grpOver p (arithAux_2 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    grpOver p (arithAux_2 r m) K (x * f) ∈ S * smDep p (arithAux_2 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (grpOverMemSubmDep_3 f hf)
/-- 由totalDegree_mul推出乘积的上界。 -/
theorem totalDegreeLeAdd_2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)
/-- 由整数约束推出submAux_151恒等式。 -/
theorem finrankBound_10 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submAux_151 q s l m κ 1 = 8 * submMaxBeta_5 q s l m κ ∧ 24 * submMaxBeta_5 q s l m κ ≤
        cardAux 1 q r s l m κ / 2 := by
  refine ⟨by simp [submAux_151, submMaxBeta_3], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold cardAux
  simp only [submMaxBeta_3]
  set T := submMaxBeta_2 q m + HomogSquarefreeCond.submMaxBeta_4 s l m + submMaxBeta q s l m
  set S := submMaxBeta_5 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring
end CardPrimeCond_9
open CardPrimeCond_9 in
/-- 由整数约束推出CardPrimeCond_9。 -/
theorem finrankBoundSubfield : CardPrimeCond_9 := by
  intro arithAllDegreesForm hL0Aux q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := finrankBound_10 q s l m κ r hq hr
  set PFC := ResGeo.PFC p
  set depAux_5 := submMaxBeta q s l m with hAsIdealIffValuation
  set B := submMaxBeta_5 q s l m κ with hB
  set G := submAux_151 q s l m κ 1
  set N := cardAux 1 q r s l m κ / 2
  set c := residualPow p PFC m M
  have hc : c ≠ 0 := (hM.map (residualPow p PFC m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0Aux PFC r h δ G c h0 hh hc
  set a := (X IhCases.polynomialMvPoly_4 : MvPolynomial (IhCases r) PFC)
  set u := (C c⁻¹ ^ G : MvPolynomial (IhCases r) PFC) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (depAux_5 + δ) = a ^ depAux_5 * aeval ![a, X IhCases.valuationEqSubring] h * (u * Q₁) + a ^ G *
      (u * a ^ depAux_5 * Q₂) +
      (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * (u * a ^ depAux_5 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ depAux_5) * hE - (a ^ δ * a ^ depAux_5) * hu1
  have hB1 : depAux_5 + κ + 1 ≤ B := by rw [hAsIdealIffValuation, hB, submMaxBeta_5]
  have hk1Aux : 1 ≤ k := by omega
  have hrootsAux_8 : grpOver p (arithAux_2 r m) PFC (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X
      IhCases.valuationEqSubring - C c) ∈
      submAux_76 p PFC r m k (mvPolyWittVector_4 p PFC r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    have e : (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c :
        MvPolynomial (IhCases r) PFC) =
        map (residualPow p PFC m) (mvPolyWittVector_4 p PFC r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, mvPolyWittVector_4, mvPolyAux_33]
    rw [e]
    exact arithAllDegreesForm p PFC r m k _ 4 hk1Aux
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ depAux_5).totalDegree ≤ depAux_5 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (grpOverMemSubmDep_14 ?_ ?_) (grpOverMemSubmDep_14 ?_ ?_)) (grpOverMemSubmDep_14 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegreeLeAdd_2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hrootsAux_8)
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h3
    omega
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond (submMaxBeta cardAux inlAux_4)
namespace PrimeGrpOverCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 取elimInrDep_8为⟨(y, 0), Nat.succ_pos m⟩。 -/
private abbrev elimInrDep_8 (r m : ℕ) (y : IhCases r) : inrE (arithAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
private theorem grpOverEqMonomial_3 (y : IhCases r) (N : ℕ) :
    grpOver p (arithAux_2 r m) K (X y ^ N) = monomial (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [grpOver, aevalId, arithAux_2, elimInrDep_8, ← pow_mul]
/-- 清分母后证明幂恒等式。 -/
private theorem finsuppEqMul (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    idlEqP p ω (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natBd, arithAux_2]
  push_cast
  field_simp
  ring
/-- 改写后证明属于smDep。 -/
private theorem grpOverMembership_2 (y : IhCases r) (N : ℕ) {ω : IhCases r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    grpOver p (arithAux_2 r m) K (X y ^ N) ∈ smDep p (arithAux_2 r m) K ω γ := by
  rw [grpOverEqMonomial_3]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
  exact h
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_396 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submMaxBeta q s l m + κ ≤ cardAux 1 q r s l m κ := by
  unfold cardAux
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : submMaxBeta q s l m + κ ≤ Arithmetic.HomogSquarefreeCond.submMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic.HomogSquarefreeCond.submMaxBeta_3, Arithmetic.HomogSquarefreeCond.submMaxBeta_5]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)
end PrimeGrpOverCond_2
open PrimeGrpOverCond_2 in
/-- 由整数约束推出PrimeGrpOverCond_2。 -/
theorem addBoundOneApply : PrimeGrpOverCond_2 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : submMaxBeta q s l m + δ ≤ submMaxBeta q s l m + κ := by omega
  have hS := addBound_396 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨grpOverMembership_2 _ _ ?_, grpOverMembership_2 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ IhCases.polynomialMvPoly_4 ≤ Arithmetic.HomogSquarefreeCond.maxBeta q r (τ ∘ elimInl r) := le_max_left _ _
    have h0 : 0 ≤ τ IhCases.polynomialMvPoly_4 := hτ _
    have hN' : ((submMaxBeta q s l m + δ : ℕ) : ℝ) ≤ (submMaxBeta q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [inlAux_4, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
/-- 由mulPosUnfold推出PrimeIsUnitCond。 -/
theorem arithAlg : PrimeIsUnitCond :=
  mulPosUnfold Arithmetic.HomogSquarefreeCond.AlgA.supportNonemptyWeightedHomogeneous hRootZeroMem hRootZeroLeOne haveICharP submLinearIndependent finrankBoundLeRfl
      arithAlg_2
    finrankBoundSubfield addBoundOneApply
end Arithmetic.AllDegreesForm.FpDual.AlgA
end

/- P.M70271 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial
/-- 化简后证明MvPolyMvPolyCond_3。 -/
theorem finCasesMvPoly : MvPolyMvPolyCond_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [mvPolyAux_33, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 由one_pos推出共轭绝对值为正。 -/
private theorem maxPos_7 (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos
/-- 由max_le推出乘积的上界。 -/
private theorem maxBound_14 {u v : ℝ} (hvAux : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hvAux (zero_le_one.trans (le_max_left _ _)))
/-- 改写后证明乘积的上界。 -/
private theorem mulLeAdd_3 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  unfold localHeight
  rw [← Real.log_mul (maxPos_7 _).ne' (maxPos_7 _).ne']
  refine Real.log_le_log (maxPos_7 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (maxBound_14 (house_nonneg _))
/-- 逐步推得Algebra.norm的上界。 -/
private theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得秩的上界。 -/
private theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ localHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intHt localHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]
/-- 由mulLeAdd_3推出NumberFieldExpCond_2。 -/
theorem arithAllDegreesForm_7 : NumberFieldExpCond_2 := fun _ _ _ x y => ⟨mulLeAdd_3 x y, finrankFinrankPosLe x⟩
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial
namespace PrimeIsUnitCond_2
/-- 改写后证明和式恒等式。 -/
theorem coeffEq_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalId p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalId, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)
/-- 由hw.map推出系数非零。 -/
theorem coeffNeZero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero
end PrimeIsUnitCond_2
/-- 由整数约束推出PrimeIsUnitCond_2。 -/
theorem mapPowCoeffEq : PrimeIsUnitCond_2 := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, PrimeIsUnitCond_2.coeffEq_8]
  exact pow_ne_zero _ (pow_ne_zero _ (PrimeIsUnitCond_2.coeffNeZero ha))
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 改写后证明该结论。 -/
theorem hcoefMvPoly : NumberFieldMvPolyCond_81 := by
  intro F _ _ q j G B hq hG hsq h01Aux hB hcoefCore
  have hsizeAux_3 : mvPolyAux_46 j G = mvPDvdEval (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmapAux, -⟩ := arithAux_47 (𝓞 F) (j : 𝓞 F) G
  have hSqrtEqSqrtNonneg : Squarefree (map (algebraMap (𝓞 F) F) (mvPolyAux_46 j G)) := by
    rw [hsizeAux_3, hmapAux, map_natCast]
    exact hbackMulEq arithAux_47 F _ _ hsq
  exact hBHcoef polynomialEqSupport polynomialCoeff_2 hcoefAlgebraMap F q (mvPolyAux_46 j G) B hq
      (hhom q hG) hSqrtEqSqrtNonneg h01Aux hB hcoefCore
end Arithmetic.AllDegreesForm.FpDual
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open MvPolynomial Arithmetic.HomogSquarefreeCond
namespace NumberFieldPrimeCond_17
/-- 逐点验证求值恒等式。 -/
theorem evalEq_241 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp
end NumberFieldPrimeCond_17
open NumberFieldPrimeCond_17 in
/-- 改写后证明该结论。 -/
theorem rangeCoeffEval : NumberFieldPrimeCond_17 := by
  intro F _ _ p _ σ q G wittVectorSubfield_16 u w hq hG hrel hg hΔ
  have htRank : rangeCoeff (map σ G) 0 1 = σ (eval ![0, 1] G) := evalEq_241 σ G
  have hmapAux : u.map σ * polynomialAux_7 (map σ G) + w.map σ * Polynomial.derivative
      (polynomialAux_7 (map σ G)) =
      Polynomial.C (σ wittVectorSubfield_16) := by
    rw [MvPolyHomogCond_21.polynomialEq_24, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := hfdefWittVector p q (map σ G) hq (hG.map σ) (htRank ▸ hg) (σ wittVectorSubfield_16) (u.map σ)
      (w.map σ) hΔ hmapAux
  exact ⟨θ, hinj, by rw [hfac, htRank]; rfl⟩
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M22142 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]
/-- 由leftMulMatrix构造matrixFinrank_5。 -/
def matrixFinrank_5 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)
/-- 逐点定义matrixFinrank_6。 -/
def matrixFinrank_6 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)
variable (P : ℕ) [Fact P.Prime] [CharP K P]
include P in
/-- 改写后证明RingHom.ker不等。 -/
private theorem ringHomNeBot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)
/-- 由ker_isPrime推出RingHom.ker。 -/
private theorem ringHomKer_11 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ
/-- 由finiteQuotient推出Finite。 -/
private theorem ringHomKer_18 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ
omit [NumberField 𝔽] [Fact P.Prime] in
/-- 改写后证明CharP。 -/
private theorem charPRingHom (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]
/-- 改写后证明所需的f存在。 -/
theorem cardEqPow_4 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩
/-- 用反证法证明所需的c存在。 -/
theorem powDistinct_2 (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := ringHomKer_11 (ringHomNeBot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ringHomKer_18 (ringHomNeBot P τ)
  have := charPRingHom P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have hNeA := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots hNeA).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))
end Arithmetic.AllDegreesForm.PairSubCond
end
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]
/-- 整理多项式得Ideal.absNorm。 -/
private theorem idealDivisibility_2 {J : Ideal (𝓞 𝔽)} (hJ0Aux : J ≠ ⊥)
    (hJA : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have hNeA : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero hNeA
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hAlgebraicNumbersDivisibility : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := hJA ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, iooCarrier_5⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [iooCarrier_5, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w hAlgebraicNumbersDivisibility)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx
omit [Fact P.Prime] in
/-- 改写后证明绝对范数恒等式。 -/
private theorem idealEqFinrank_6 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
/-- 由整数约束推出Ideal.span不等。 -/
private theorem idealDistinct_4 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this
/-- 改写后证明所需的x存在。 -/
private theorem xNePadicValNat {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      multiplicity P (Ideal.absNorm (Ideal.span {x})) = multiplicity P (Ideal.absNorm I) := by
  obtain ⟨hPb, hEvalGtElim⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hL0Aux : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [hL0Aux, sup_bot_eq] at hcop
    exact hEvalGtElim hcop
  have hL0Aux : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hltCore : Ideal.absNorm L ≠ 0 := fun h => hL0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    idealDivisibility_2 P hL0Aux (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI hltCore, padicValNat.eq_zero_of_not_dvd hnd, add_zero]
/-- 由整数约束推出所需的a存在。 -/
theorem aNePadicValInt (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hMvPolyEq_4 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4
  have hker0 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have hvAux : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      multiplicity P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := xNePadicValNat P hker0
  obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ0Aux : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hJA
    exact hPb hJA
  obtain ⟨b, hb, hb0Aux, hbv⟩ := xNePadicValNat P hJ0Aux
  refine ⟨a, b, ha0, hb0Aux, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [hvAux, hav, hnorm, padicValNat.prime_pow]
  · have real56 : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    have coeff52 := congrArg (multiplicity P) (idealEqFinrank_6 (𝔽 := 𝔽) P)
    rw [hJA, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) real56,
      padicValNat.prime_pow, padicValNat.prime_pow] at coeff52
    rw [hvAux, hbv]
    omega
  · intro c hc
    rw [hJA, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb
end Arithmetic.AllDegreesForm.PairSubCond
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]
/-- 用反证法证明所需的C存在。 -/
theorem matrixFinrankEq_2 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, matrixFinrank_5 ω b = C * matrixFinrank_6 P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let signType3 : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have hInjectiveEqRingHom : Function.Injective signType3 := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff signType3 hInjectiveEqRingHom, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp signType3
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra hNeA
    obtain ⟨c, hc⟩ := powDistinct_2 P τ hf i.isLt j.isLt (fun h => hNeA (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hkerAux : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (hkerAux i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have mulLeAdd : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [mulLeAdd, LinearMap.sum_apply] at h
  simp only [matrixFinrank_5, matrixFinrank_6, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl
end Arithmetic.AllDegreesForm.PairSubCond
section
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open APF Matrix
variable {K : Type} [Field K] {M : FMS.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]
/-- 按条件分段定义mat108。 -/
def mat108 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0
/-- 要求X.map的上界。 -/
def DerMid (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X
/-- 改写后证明和式的上界。 -/
theorem addBd21 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arAct5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
/-- 改写后证明X.map的上界。 -/
theorem matLeS {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩
/-- 改写后证明DerMid。 -/
theorem oneKroneckerOneSubmSystem [DecidableEq n] (X : M.Sub (ι × n)) : DerMid X 1 := by
  rw [DerMid, one_kronecker_one, SMS.Sub.matEqS]
/-- 改写后证明DerMid。 -/
theorem DerMid.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T + T') := by
  rw [DerMid, kronecker_add]
  exact (addBd21 _ _ X).trans (sup_le h h')
/-- 改写后证明DerMid。 -/
theorem DerMid.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : DerMid X T) (s : K) :
    DerMid X (s • T) := by
  rw [DerMid, kronecker_smul]
  exact (matLeS s _ X).trans h
/-- 改写后证明乘积恒等式。 -/
theorem matrixEq_697 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
/-- 改写后证明DerMid。 -/
theorem DerMid.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T * T') := by
  rw [DerMid, matrixEq_697, ← SMS.Sub.hIdL]
  exact (SMS.Sub.monoE _ h').trans h
section EndSubmCond
variable {f : ℕ} (V : Matrix (Fin f) n K)
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqDiagonal_2 [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]
/-- 改写后证明乘积恒等式。 -/
theorem mulEqDiagonal_11 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]
/-- 改写后证明乘积恒等式。 -/
theorem addEqDiagonal {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]
/-- 分情形证明乘积恒等式。 -/
theorem mulEqDiagonal_12 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]
end EndSubmCond
variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)
/-- 用归纳法证明所需的D存在。 -/
theorem isIntegralDistinct_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, DerMid X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, DerMid X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, oneKroneckerOneSubmSystem X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := addEqDiagonal V (hχ (c i j)) (mulEqDiagonal_12 V (-χ j (c i j)) (matrixEqDiagonal_2 V))
      have h2 := mulEqDiagonal_11 V (mulEqDiagonal_12 V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((oneKroneckerOneSubmSystem X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNeA := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNeA
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])
/-- 化简后证明arAct恒等式。 -/
theorem arithActionEq_96 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arAct M.W (mat108 ι (V i)) x k := by
  simp only [arEqSum, kroneckerMap_apply, mat108, of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp
omit [Fintype ι] [Fintype n] in
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_723 (s : K) (v : n → K) : mat108 ι (fun l => s * v l) = s • mat108 ι v := by
  ext k p
  simp only [mat108, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 逐点验证X.map恒等式。 -/
theorem matrixEqSubmSystem_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SMS.Sub.pi fun i => X.map (mat108 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SMS.Sub.smsIff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (arithActionEq_96 V x k i).symm
  · intro z hz
    have hz' := fun i => SMS.Sub.smsIff.1 hz i
    choose y hy hyz using hz'
    choose D hD hVD using isIntegralDistinct_3 ρ V χ c X hX hχ hc
    refine ⟨∑ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arAct M.W (mat108 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← arActE, ← matrixEq_697, hVD i, arithActionEq_96, row, matrixEq_723, actE,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]
/-- 改写后证明秩恒等式。 -/
theorem matrixEq_309 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FMS.rank (X.map (mat108 ι (V i))) := by
  rw [matrixEqSubmSystem_3 ρ V χ c X hX hχ hc, FMS.smsEqSum]
/-- 由线性关系推出秩的上界。 -/
theorem matrixBound_74 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (modAux : DerMid X A) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        FMS.rank X := by
  have h := FMS.rankMapKer ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SMS.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf modAux (SMS.Sub.comapSmIff.1 ?_)
    rw [SMS.Sub.hIdL, ← matrixEq_697, hA, kronecker_zero, SMS.Sub.matEqBot]
  linarith [FMS.strictrank.monotone hle]
/-- 改写后证明秩的上界。 -/
theorem matrixBound_64 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrixEq_697, ← SMS.Sub.hIdL]
  exact FMS.subBd3 _ _
end Arithmetic.AllDegreesForm.PairSubCond
end
end
end

/- P.M02612 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
  [DecidableEq ι]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem matrixEq_207 (b : Basis n R S) (c : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [funcGtCardEq, h, Matrix.one_apply]
/-- 分情形证明乘积恒等式。 -/
private theorem matrixEq_651 [Fintype ι] (b : Basis n R S) (c c' : S) :
    funcGtCardEq b (c • (1 : Matrix ι ι S)) * funcGtCardEq b (c' • (1 : Matrix ι ι S)) =
      funcGtCardEq b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrixEq_207, matrixEq_207, matrixEq_207, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem algebraMapEqMatrix [Fintype ι] (b : Basis n R S) (r : R) :
    funcGtCardEq b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrixEq_207, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 =
      i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]
end Regular
section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_3 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 用外延性验证matZ恒等式。 -/
private theorem matrixEq_607 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽)
    (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matZ ℚ (funcGtCardEq ω t) = funcGtCardEq b (mvPolyFractionRing t) := by
  ext k i
  simp only [matZ, funcGtCardEq, mvPolyFractionRing, Matrix.map_apply, Matrix.of_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, reprEq_3 ω b hb]
end Cast
/-- 分情形证明mvPolyFractionRing恒等式。 -/
private theorem matrixEq_269 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [mvPolyFractionRing, h]
/-- 分情形证明matZ恒等式。 -/
private theorem matrixEq_165 {ι : Type} [DecidableEq ι] (q : ℤ) :
    matZ ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
        smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]
section Index
variable {A : AGG} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)
/-- 由Matrix推出A.realize恒等式。 -/
private theorem grpOverEq_26 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.realize ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.realize_inf_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4,
      top_inf_eq,
    APF.AGG.subE2] at h
/-- 改写后证明A.localReal恒等式。 -/
private theorem relEq_83 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (S : A.M.Sub κ)
    (ht : S.map (matZ ℚ t) = S) (hs : S.map (matZ ℚ s) = S) :
    A.localReal ℓ t S = (A.pl ℓ).T.rel (A.realize ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have algebraicClosureAux_18 : (A.realize ℓ S).map t ≤ A.realize ℓ S := (A.map_realize_le ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.realize ℓ S).map s ≤ A.realize ℓ S := (A.map_realize_le ℓ s S).trans_eq (by rw [hs])
  have hPrimrecSuccEqZero_3 : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.isPurerank ℓ S).1).2.1
  have range117 : (A.realize ℓ S).map t = A.realize ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf algebraicClosureAux_18 (SMS.Sub.monoE t hPrimrecSuccEqZero_3)) ?_
    have hc : (A.realize ℓ S).comap t ≤ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SMS.Sub.comapEqV]
      exact SMS.Sub.monotoneSetoid t (SMS.Sub.comapSmIff.1 hXs)
    have hinAux : (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap t ≤ A.realize ℓ S :=
      (inf_le_inf_left _ hc).trans (grpOverEq_26 ℓ hq S).ge
    rw [inf_comm, ← SMS.Sub.comapSm2]
    exact SMS.Sub.monoE t hinAux
  rw [APF.AGG.localReal, ht]
  refine RelEdist.rel3 (A.pl ℓ).T.toMSys ?_
  rw [inf_eq_right.2 algebraicClosureAux_18, range117]
/-- 用外延性验证和式恒等式。 -/
private theorem addEqENNReal {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htsAux : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (matZ ℚ t) = S) :
    A.localReal ℓ s S + A.localReal ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FMS.rank S) := by
  have hkerAux : SMS.Sub.comap (matZ ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SMS.Sub.comap (matZ ℚ s) ⊥ ≤ SMS.Sub.comap (matZ ℚ s) (SMS.Sub.comap (matZ ℚ t) ⊥) :=
          SMS.Sub.monotoneSetoid _ bot_le
      _ = SMS.Sub.comap (matZ ℚ (t * s)) ⊥ := by
          rw [SMS.Sub.comapEqV]
          congr 1
          ext i j
          simp [matZ, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htsAux, matrixEq_165, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit,
            SMS.Sub.comapIffVal4]
  have h := APF.AGG.relEqEvalNe ℓ s t S
  have himgAux : APF.AGG.ratIm t S = S := ht
  have honeA : A.localReal ℓ (1 : Matrix κ κ ℤ) S = 0 := APF.AGG.localImInverse ℓ (Matrix.mul_one 1) S
  have himg1 : APF.AGG.ratIm (1 : Matrix κ κ ℤ) S = S := by
    show S.map (matZ ℚ 1) = S
    rw [matZ, Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS]
  have hk : APF.AGG.restrictedKernel s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hkerAux, inf_bot_eq]
  rw [himgAux, hk, APF.AGG.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst,
    APF.AGG.localzsmul ℓ hq, honeA, zero_add, himg1] at h
  exact h.symm
end Index
section Lipschitz
variable {L : Type} [Lattice L] [RLat L]
/-- 由线性关系推出差的上界。 -/
private theorem subLeMul_7 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * RLat.rkDist x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [RLat.rkDist]
    linarith
  have h₂ : F y - F x ≤ c * RLat.rkDist x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [RLat.rkDist]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩
/-- 由多项式不等式推出乘积恒等式。 -/
private theorem leLePosLeAddEq {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hvAux : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * RLat.rkDist x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ RLat.rkDist x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ RLat.rkDist x y :=
        (RLat.subBd y x).trans_eq (RLat.supInfCommEq y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hvAux])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := RLat.valNonneg8 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hvAux]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))
end Lipschitz
/-- 整理多项式得该结论。 -/
theorem normNatAbs : ArithAllDegreesFormCond_43 := by
  intro unifEqRoot hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with circleMapAux_6
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [circleMapAux_6] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [circleMapAux_6] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hvAux : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by
    simp [circleMapAux_6, padicValInt, Int.natAbs_abs]
  set t := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with adicAbvAddLeMax_2
  set s := funcGtCardEq ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_defCore
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_defCore, adicAbvAddLeMax_2, matrixEq_651, mul_comm, ← ha', hqc, algebraMapEqMatrix]
  have htsAux : t * s = q • 1 := by
    rw [hs_defCore, adicAbvAddLeMax_2, matrixEq_651, ← ha', hqc, algebraMapEqMatrix]
  have edgeAux_6 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [matrixEq_607 ω E.b E.b_eq, matrixEq_269, ← E.st.map,
        SMS.Sub.smulSmulEq hc'.isUnit,
      SMS.Sub.matEqS]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) + A.localReal ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FMS.rank S) := by
    intro S
    rw [addEqENNReal ℓ hq hst htsAux _ (edgeAux_6 a ha S), E.st.logAbs, hd, mul_assoc]
  have hSubAux_3 : ∀ S : E.B.M.Sub ι, A.localReal ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSubAux_2 : ∀ S : E.B.M.Sub ι, A.localReal ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matZ ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.localReal ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [relEq_83 ℓ hq hwu _ (hu S) (hw' S), relEq_83 ℓ hq hwu _ (hu S') (hw' S')]
    exact RelEdist.relBd3 _ ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hHmonoEq_6 := hmono hst (edgeAux_6 a ha) (edgeAux_6 a' hSubtypeDistinct)
  have hHmonoEq_10 := hmono htsAux (edgeAux_6 a' hSubtypeDistinct) (edgeAux_6 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localReal ℓ s (E.st.e ι S)).toReal with hG
  have monicAux_34 : Monotone F := fun S S' h => ENNReal.toReal_mono (hSubAux_3 S') (hHmonoEq_6 h)
  have monicAux_33 : Monotone G := fun S S' h => ENNReal.toReal_mono (hSubAux_2 S') (hHmonoEq_10 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSubAux_2 S) (hSubAux_3 S),
        ENNReal.toReal_ofReal (mul_nonneg hc (FMS.valNonneg5 S))] at h
    rw [FMS.subCardEq, ← h, hF, hG]
    ring
  have hlip := subLeMul_7 monicAux_34 monicAux_33 hFG
  have injectiveWord : ∀ S', E.B.StepGen S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal
        (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S')),
      FMS.subCardEq]
  have key := leLePosLeAddEq hc (Nat.cast_nonneg _) hlip _ injectiveWord
      (fun S ε hε => (unifEqRoot A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hSubAux_3 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FMS.subCardEq]
end Arithmetic.AllDegreesForm
end
section
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Matrix PairSubCond
namespace SmulEqSmulLe
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
/-- 分情形证明matZ恒等式。 -/
theorem matrixEq_643 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : 𝓞 𝔽) :
    matZ K (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrank_5 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply]
  · simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply, h]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 改写后证明和式恒等式。 -/
theorem reprEq_18 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixFinrank_7 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
    (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrank_6 P ω τ f * matrixFinrank_5 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrank_6 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrank_6, matrixFinrank_5, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, reprEq_18 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]
end SmulEqSmulLe
open SmulEqSmulLe in
/-- 用归纳法证明该结论。 -/
theorem hprimePrime : ArithAllDegreesFormCond_42 := by
  intro hprime hscAux A 𝔽 _ _ ω E isIntegralAux_184 π ι _ S
  classical
  obtain ⟨P, hSmulLe⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* AlgClosZMod P := Pair.rkBd ⟨P, hSmulLe⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hSmulLe
  obtain ⟨f, rEqZero, hf⟩ := cardEqPow_4 (P : ℕ) τ
  obtain ⟨a, b, ha0, hb0Aux, valuationAux_89, hva, hvb, hbker⟩ := aNePadicValInt (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrixFinrankEq_2 (P : ℕ) ω τ hf hbker
  set V := matrixFinrank_6 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    rw [e, actE, arEqEval]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) =
        (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, actE, arEqEval, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuationEq_58 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map
      (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, matrixOfApplyEq ω E.b_eq]
  have hstab : ∀ c, DerMid X (matrixFinrank_5 ω c) := by
    intro c
    rw [DerMid, ← matrixEq_643]
    refine (A.map_red_le_and_rel_le P _ _).1.trans ?_
    rw [valuationEq_58]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hMatrixBound_15 : ∀ c : 𝓞 𝔽, c ≠ 0 → FMS.rank X - FMS.rank
      (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S := by
    intro c hc
    have h2 := (A.map_red_le_and_rel_le P (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuationEq_58, smul_eq c hc, matrixEq_643] at h2
    have hidx := hscAux A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X)
        (B := X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FMS.rank X = ((A.res P).M.rel X
        (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))).toReal +
        FMS.rank (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) := by
      rw [FMS.rank, hsplit, ENNReal.toReal_add (FMS.relNe _ _) (FMS.relNe _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hFinrankEq_31 : FMS.rank X = (finrank ℚ 𝔽 : ℝ) * FMS.rank S := by
    rw [hX, A.rank_red, E.st.logAbs, Fintype.card_fin]
  have hLogEqMulZero : 0 ≤ FMS.rank S := ENNReal.toReal_nonneg
  have mulLeAdd : ∀ i : ℕ, FMS.rank (X.map (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [mat108, matrixFinrank, hτ]
    | succ i ih =>
      rw [← ih, ← isIntegralAux_184 P (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [mat108, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (powDistinct_2 (P : ℕ) τ hf i.2 j.2
        (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrixEq_309 (matrixFinrank_5 (K := AlgClosZMod P) ω) V
      (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (matrixFinrank_7 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FMS.rank (X.map (mat108 ι (V i))) = L := fun i => mulLeAdd i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVa : V * matrixFinrank_5 (K := AlgClosZMod P) ω a = 0 := by
    rw [hV, matrixFinrank_7, valuationAux_89]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hupAux := matrixBound_74 V X hVa (hstab a)
  have hca := hMatrixBound_15 a ha0
  have hlowAux := matrixBound_64 X C V hC
  have hcb := hMatrixBound_15 b hb0Aux
  have hPadicValIntEq_2 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hPadicValIntEq_3 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast rEqZero
  show FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) = FMS.rank S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FMS.rank S := by nlinarith
  have h2 : (f : ℝ) * FMS.rank S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')
end Arithmetic.AllDegreesForm
end
end
end
