import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.RankComparison
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegerDistributions2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators4
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators5
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators6
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators7

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 用迹、整方程和共轭绝对值估计整环生成元及其表示中的系数。 估计盒子中的格点数，在有限平均中控制相应子模的核与秩。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 -/

/- P.M58451 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem SrCan.expLeRange (S : SrCan dep) (t : WCP.inrE dep → ℕ) {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal (t + a)) := by
  have rank := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have image := powSucc ((S.mvPolyMonom_2 a).oneLeVal t)
  have kernel := powSucc (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith

namespace RPosPiUnivIccTheory
variable (S : SrCan dep)

private theorem subBound_42 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submodAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submodAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem framePreEq_11 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem framePreLeCard : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _]

private theorem rkLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le

private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le

/-- 清除分母后证明与秩有关的存在性结论。 -/
private theorem subLeMul_8 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_2 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_42 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [rkLeNcard S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_11, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_11, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end RPosPiUnivIccTheory

theorem appE2 (dep : ι → ℕ) : DepCond_6 dep fun S C => ∃ t, S.GeneralPositionA t C := by
  refine ⟨5 * (13 * Fintype.card (WCP.inrE dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := RPosPiUnivIccTheory.subLeMul_8 S rfl
  rw [RPosPiUnivIccTheory.frameIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound

end APF.PPM.WittGeo
end
end

/- P.M80423 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial DegreeOfOneDegreeOfZeroTheory

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem valueNonneg_250 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_250 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem oneBound_57 : 1 ≤ logAux_4 F := by
  unfold logAux_4
  have h6Aux : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExp F) :=
    Real.log_le_log (by norm_num) (by linarith [unfoldFinrankLe F])
  linarith [valueNonneg_250 F]

private theorem finrankLeExpLog : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F := by
  unfold expLog
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8Aux : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem houseBound_31 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem numberFieldLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

/-- 选取 δ 使 δ ∈ differentIdeal ℤ (𝓞 F)。 -/
private theorem differentIdealNeHouse_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNeA : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDiscr F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDiscr
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F _ (fun _ => Real.exp (logRootDiscr F)) hNeA
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := unfoldFinrankLe F
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_250 F)
  have hlowAux : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal_2 w).1
    have h2 : 1 ≤ finrankExp F * Real.exp (logRootDiscr F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlowAux (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine numberFieldLeR fun w => (hbal_2 w).2.trans (le_of_eq ?_)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine numberFieldLeR fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlowAux w)

end Field

section ExpHalfOneLeFloorIffTheory

/-- 以 ((a : ℝ) + 1) ^ r 为上界。 -/
private theorem finsuppAntidiagLeCard (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

/-- 以 Real.exp (70 * (a + 1) ^ 2 * Λ) * B 为上界。 -/
private theorem expBound_113 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0Aux : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowLePowRight_3 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hExpEqBy_14 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8Aux : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hOrderBd : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpEq_58 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpEq_59 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpEq_77 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8Aux, hOrderBd]
  have hinAux : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])
    have e3A : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3A, e4, e5]
  have cofNorm : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul hinAux (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpEq_59
        (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixMulApplyCond := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with expAux_165
  have hFinsuppAntidiag : 0 ≤ MatrixMulApplyCond := by positivity
  have dirAux_12 : D * MatrixMulApplyCond + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hMap_3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])))
    calc D * MatrixMulApplyCond ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hEb hFinsuppAntidiag (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hMap_3]; ring
  have hT2Impl : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul dirAux_12 (mul_le_mul_of_nonneg_left hExpEq_77 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ cofNorm hT2Impl
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]

end ExpHalfOneLeFloorIffTheory

/-- 利用单调性证明条件 ArithAllDegreesFormCond_31。 -/
theorem sizeLog : ArithAllDegreesFormCond_31 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P mat954 hle
  classical
  obtain ⟨hValueNonneg_25, hMulBound_27, hΛ⟩ := hP.size
  have hs := hP.normLeHeight
  have diffExp : 0 ≤ Real.log (expLog F) := by unfold expLog; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogEqBy_23 : logAux_4 F ≤ Λ := by linarith
  have realAux_47 : 1 ≤ Λ := (oneBound_57 F).trans hLogEqBy_23
  have hDegree : (r : ℝ) ≤ Λ := by linarith [oneBound_57 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrankLeExpLog F).trans ?_
    calc expLog F = Real.exp (Real.log (expLog F)) :=
          (Real.exp_log (by unfold expLog; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [oneBound_57 F])
  obtain ⟨δ, hByEq_23, hMvPolyDistinct_6, hMinLeRightEq, hAlgOfSizeEq_3⟩ := differentIdealNeHouse_2 F
  have hHouseEqExpLeExp_2 : house (δ : F) ≤ Real.exp Λ := hMinLeRightEq.trans (Real.exp_le_exp.2 hLogEqBy_23)
  choose RangeIsAlgClosedCond finsuppAntidiagAux_2 finsuppAntidiagAux using hD F r s ℓ Λ δ hP hByEq_23 hHouseEqExpLeExp_2
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hMvPolyDistinct_6 hsurj (fun i => ⟨RangeIsAlgClosedCond i, finsuppAntidiagAux_2 i⟩) P mat954
  obtain ⟨κ, hFinsuppAntidiag_2, hLogFactorial⟩ := hK F r s ℓ Λ hP
  have hValueNonneg_22 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evalEqZero_4 s := hFinsuppAntidiag_2 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hFinsuppAntidiag_2] at hmem
  obtain ⟨q, hq⟩ := existsMvPoly_3 s κ hValueNonneg_22 a P hmem
  have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hMvPolyDistinct_6
  choose c hc using fun f => huFractionalIdeal F (q f) (δ ^ a) hAddStrictBound_2
  obtain ⟨ofRealMulVec, hxr⟩ : ∃ ofRealMulVec : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, ofRealMulVec f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have hFinrankExpEqBy : finrankExp F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hLogEqBy_23)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith [unfoldFinrankLe F])]
    have := Real.one_le_exp (valueNonneg_250 F)
    nlinarith [unfoldFinrankLe F]
  have hHouseEqBy_11 : ∀ f, house ((ofRealMulVec f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hHouseEqBy_10 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseEqExpLeExp_2 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply numberFieldLeR
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExp F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hFinrankExpEqBy ((houseBound_31 w _).trans hHouseEqBy_10) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hMulLeOne_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    simpa [hValueNonneg_22 j] using mvPolyAeval_19 s (κ j)
  have hOneLeMul_2 : ∀ f : Fin a → Fin (4 ^ r), DegreeCoeffCond a (mvPolyAux_25 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun k => mvPolyAux_25 s (κ (f k)))
      (β := fun k => mvPolyAux_25 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => hMulLeOne_3 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prodEq_11]
  obtain ⟨specCommRingCat_9, hValueNonneg_4⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * mvPolyAux_25 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : DegreeCoeffCond a specCommRingCat_9 0 := by
    have h := DegreeCoeffCond.mprA Finset.univ (fun f _ => DegreeCoeffCond.polyAbs (c f) (hOneLeMul_2 f))
    simpa [← hValueNonneg_4] using h
  have hsplit : (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) =
      ∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9 := by
    rw [hValueNonneg_4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmainA : DegreeCoeffCond (a + 1) (mvPolyAux_25 s P)
      (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9) :=
    hsplit ▸ hq
  have hhom := sumMemFinsuppAntidiag hValueNonneg_21
  have hMvPolyEq_67 : ∀ i, DegreeCoeffCond 1 (mvPolyAux_25 s (RangeIsAlgClosedCond i)) 0 := fun i => by
    refine DegreeCoeffCond.trans' (DegreeCoeffCond.mono (finsuppAntidiagAux_2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      DegreeCoeffCond a (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun i => mvPolyAux_25 s (RangeIsAlgClosedCond i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => finsuppAntidiagAux_2 i) (fun i _ => hMvPolyEq_67 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [mvPolyEq_92, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨ofRealIdentity, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 ofRealIdentity hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hOneLeLog hliftAux_3 using fun f => hlift (ofRealMulVec f)
  choose Le hLe hliftCoeff using fun μ : Fin r →₀ ℕ => hlift (specCommRingCat_9.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B →
      DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hLogFactorial (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i, ?_, ?_⟩
  · have h1 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
      rw [mvPolyEq_104]
      refine DegreeCoeffCond.mprA _ fun f _ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Lx f)) (β := C (ofRealMulVec f))
        (by simpa [hliftAux_3 f] using mvPolyAeval_19 s (Lx f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hOneLeMul_2 f)
      rwa [zero_add] at h
    have h2 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        RangeIsAlgClosedCond i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (specCommRingCat_9.coeff μ)) := by
      rw [mvPolyEq_104, Finset.mul_sum]
      refine DegreeCoeffCond.mprA _ fun μ hμ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Le μ)) (β := C (specCommRingCat_9.coeff μ))
        (by simpa [hliftCoeff μ] using mvPolyAeval_19 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := DegreeCoeffCond.polyAbs (δ ^ a) (DegreeCoeffCond.symm' hhom)
    have h4 := DegreeCoeffCond.add h1 (DegreeCoeffCond.trans' h2 h3)
    rw [← addEq_76] at h4
    exact DegreeCoeffCond.trans' h4 (DegreeCoeffCond.symm' hmainA)
  · have cofNorm : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hOneLeLog f) (hKle f)
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hHouseEqBy_11 f
    have hS1 := DegreeOfCoeffCond.mprA Finset.univ (fun f _ => cofNorm f)
    have hcoefA : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((specCommRingCat_9.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdegAux : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmainA μ (by omega)
      have hc' : (mvPolyAux_25 s P).coeff μ =
          ∑ f, ofRealMulVec f * (mvPolyAux_25 s (∏ k, κ (f k))).coeff μ + δ ^ a * specCommRingCat_9.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hMvPolyEq_17 : (δ : F) ≠ 0 := by exact_mod_cast hMvPolyDistinct_6
      have he : ((specCommRingCat_9.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hMvPolyEq_17, one_pow]
        rw [hc']; push_cast; linear_combination (-((specCommRingCat_9.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
          (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hHouseEqBy_11 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
                (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hAlgOfSizeEq_3 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2Impl : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        DegreeOfCoeffCond ℓ (4 * a + 1) (Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hHmulNEq := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ RangeIsAlgClosedCond (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => finsuppAntidiagAux i)
      simp only [hsum, Nat.cast_ofNat] at hHmulNEq
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hHmulNEq
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoefA μ hμ
    have coeff52 := DegreeOfCoeffCond.add hS1 (DegreeOfCoeffCond.mprA _ hT2Impl)
    refine DegreeOfCoeffCond.mono coeff52 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact expBound_113 a r Λ B _ _ realAux_47 hDegree hB (by positivity) hbl (finsuppAntidiagLeCard r a)

end Arithmetic.AllDegreesForm
end
end

/- P.M96868 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

/-- 用反证法证明 R, (∀ i, f i ∈ I) 等条件。 -/
private theorem idealNotMem {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (hNeA : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hspanA : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have indicatorAux_20 : t ∉ I := fun h ↦ ht (hIM h)
  have hMulEq_30 : π ∉ I := by
    intro h
    refine hNeA (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left indicatorAux_20
  have hGLeM : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (hGLeM i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hspanA π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have hMulEqSum : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, hMulEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have hSumEq_7 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right hMulEq_30
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! hallAux
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (hallAux i)
    exact ht (by simpa using M.add_mem (hIM hSumEq_7) hs)
  have hgjAux : g j ∉ I := by
    intro hgIImpl
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ hgIImpl) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact hMulEq_30 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with hJA
  have hSubEq_4 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [hJA, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have ht2Aux : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hspanA P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have hidAux : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [hidAux]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i)))
      exact (hI.mem_or_mem this).resolve_right hgjAux
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have hSubmodEq_24 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, hHsplit_3⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv ht2Aux
    have hrepr : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * hHsplit_3 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [hrepr]
    exact add_mem (Submodule.smul_mem_smul (hGLeM j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', hByEq_33, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N hSubmodEq_24 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' hByEq_33
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem mulEq_796 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, hAsIdealNotMem⟩ := IsConcreteLE.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply hAsIdealNotMem
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := IsConcreteLE.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem valueEqAeval_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    valueAux s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [valueAux, phaseAux, map_sum, map_prod]

/-- 逐步推得条件 ArithAllDegreesFormCond_22。 -/
theorem hsurjMvPoly : ArithAllDegreesFormCond_22 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with hDerivativeEq_4
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (valueEqAeval_2 s c).symm.trans hc⟩
  have hrel : evalEqZero_4 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have hIsMaxEqIdeal : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at hIsMaxEqIdeal
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hIsMaxEqIdeal)
  have hNeA : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have hkerAux : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hMBd⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq hMBd
  obtain ⟨π, hπ, a, ha, hloc⟩ := mulEq_796 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine idealNotMem hM hle hNeA g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

open Finset

private lemma degreeIff_3 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma degreeBoundAux {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma addStrictBound_7 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def degreeAux_4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma degreeStrictBound_3 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ addSubmonoidIffCoeff r m)
    (hν : ν ∈ addSubmonoidIffCoeff r m) (h : DegreeMvPolyCond i₁ i₂ ν μ) : degreeAux_4 m i₁ i₂ ν < degreeAux_4 m i₁ i₂ μ := by
  have hμm := (degreeIff_3.1 hμ).2
  have hSubmodChartEq_3 := (degreeIff_3.1 hν).2
  have hμ₁ := degreeBoundAux μ i₁
  have hμ₂ := degreeBoundAux μ i₂
  have hν₁ := degreeBoundAux ν i₁
  have hν₂ := degreeBoundAux ν i₂
  unfold degreeAux_4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact addStrictBound_7 (addStrictBound_7 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact addStrictBound_7 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def finsuppEquivMapDomain {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma equivEq_21 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsuppEquivMapDomain i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsuppEquivMapDomain, Finsupp.equivMapDomain_apply]

private lemma degreeEq_8 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsuppEquivMapDomain i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, equivEq_21]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma equivEqEq {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsuppEquivMapDomain i₁ i₂ (finsuppEquivMapDomain i₁ i₂ μ) = μ := by
  ext j
  simp [equivEq_21]

private def rangeBiUnion_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma degreeIff_6 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ rangeBiUnion_2 r k ↔ μ.degree ≤ k := by
  simp only [rangeBiUnion_2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

/-- 用归纳法证明 (rangeBiUnion_2 r k).card ≤ (r + 1) ^ k。 -/
private lemma cardLePow_53 (r k : ℕ) : (rangeBiUnion_2 r k).card ≤ (r + 1) ^ k := by
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    have hsub : rangeBiUnion_2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [degreeIff_6, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : rangeBiUnion_2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ rangeBiUnion_2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [degreeIff_6] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, degreeIff_6.2 hk⟩, by simp⟩
      · have hNeA : ∃ i, μ i ≠ 0 := by
          by_contra hallAux
          simp only [not_exists, not_not] at hallAux
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hallAux i] at hk
          omega
        obtain ⟨i, hi⟩ := hNeA
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have haddAux : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hdegAux : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← haddAux]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ rangeBiUnion_2 r k := degreeIff_6.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using haddAux
    calc (rangeBiUnion_2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (rangeBiUnion_2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma finsuppEq_69 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

/-- 利用外延性证明条件 RankInjOnCond。 -/
theorem codeEquivFin : RankInjOnCond := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := addSubmonoidIffCoeff r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hcode : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => degreeAux_4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hkeyAux : degreeAux_4 m i₁ i₂ μ = degreeAux_4 m i₁ i₂ ν := by
        rcases lt_trichotomy (degreeAux_4 m i₁ i₂ μ) (degreeAux_4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (addStrictBound_7 hlt (hcode μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (addStrictBound_7 hgt (hcode ν hν)))
      have hc : code μ = code ν := by
        simp only [hkeyAux] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact addStrictBound_7 (degreeStrictBound_3 hμ hν h) (hcode ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsuppEquivMapDomain i₁ i₂) (finsuppEquivMapDomain i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      rw [degreeEq_8, equivEq_21, Equiv.swap_apply_right]
  · calc (addSubmonoidIffCoeff r m).card ≤ (rangeBiUnion_2 r m).card := by
          refine card_le_card fun μ hμ => degreeIff_6.2 ?_
          exact (degreeIff_3.1 hμ).2.le
      _ ≤ (r + 1) ^ m := cardLePow_53 r m
  · have hsub : (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hSingleEqFinsupp, hdegAux⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsuppEq_69 hdegAux).symm⟩
      rw [mem_Ico, ← hdegAux]
      exact degreeIff_3.1 hSingleEqFinsupp
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem arithmeticAllDegreesForm_45 : RankInjOnCond := codeEquivFin

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm

/-- 由 code 推出 CodeDenominatorFiniteCodeData。 -/
theorem codeInlDerivative : CodeDenominatorFiniteCodeData where
  code := finrankFinrankPos_11
  inlDerivative := valueNonnegFinrank arithmeticAllDegreesForm_25 finrankFinrankPos_10 arithmeticAllDegreesForm_20
      houseKey (houseAux finrankFinrankPos_8)
  denominator := mvPolyAux_241
  finite := arithmeticAllDegreesForm_24
  infinite := hsizeFinrankBound
  kernel := singleHkMatrixCast
  matrixCard := indicatorEqFinrank
  dualAux_3 := expHP
  extend := hsHr
  value := hbFrame
  generators := liftFinsuppAux
  mvPolyNorm := hdiffPos basisFinrankTraceEq arithmeticAllDegreesForm_21
      mvPolyAux_293
  conductor := eqZeroOrPosAbsurd
  maximal := arithmeticAllDegreesForm_26
  codeAux := hsurjMvPoly
  power := hsurjHdiff
  symbol := sizeLog
  codeAux_2 := eqZeroOrPosAbsurd_3
  suppIdeal := arithmeticAllDegreesForm_23
  code3 := arithmeticAllDegreesForm_39
  normal := arithmeticAllDegreesForm_33
  inverse := mvPolySubIff
  parameter := arithmeticAllDegreesForm_36
  small := eqZeroOrPosLow
  monomial := hleadMonomCond
  shift := arithmeticAllDegreesForm_31
  order := arithmeticAllDegreesForm_45
  flag := hcondHlift
  hkConstantCoeff := germAux_2
  presentation := arithmeticAllDegreesForm_22
  data := unfoldOneBound

theorem dualValue : NumFieldIndicatorEq := dualValue_2 codeInlDerivative

end Arithmetic.AllDegreesForm
end

/- P.M92376 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial

private theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, wittFrob3, wittFrob3, map_pow,
    WittVector.map_coeff]

/-- 利用外延性证明条件 PrimeDepCond_30。 -/
theorem depSubsingletonOrNontrivial (h : PrimeDepCond_13) : PrimeDepCond_30 := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← depEqRange (fun l i => rangeCoeff3 c (dep l) (wittVector_28 p i (Pt.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, one81 hc]) hM, depAux_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeff c _ (gen dep K ν : psIdl K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : psIdl K dep →+* A).comp (C : K →+* psIdl K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : psIdl K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, wittVectorEq_49, RingHom.coe_coe, gen19]
  rfl

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M83786 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP MvPolynomial

namespace PrimeDepCond_19

theorem wittVectorEq_134 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    wittVector_28 p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end PrimeDepCond_19

theorem depUnfold_2 : PrimeDepCond_19 := by
  intro p _ ι _ _ dep c K _ z
  unfold depAux_26 dep23
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [wittVec2, PrimeDepCond_19.wittVectorEq_134, map_intCast]

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M56831 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial

theorem depMapProd : PrimeDepCond_18 := by
  intro p _ ι _ dep c K _ y hc
  rw [depAux_26, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [rangeCoeff, constantCoeff_X, one81 hc]

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
