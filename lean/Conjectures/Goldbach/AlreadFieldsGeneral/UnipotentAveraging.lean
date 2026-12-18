import Conjectures.Goldbach.AlreadFieldsGeneral.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsGeneral.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators3
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators4
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators6
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators8
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators9
import Conjectures.Goldbach.AlreadFieldsGeneral.WittCellGeometry
import Conjectures.Goldbach.AlreadFieldsGeneral.WordMatrices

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

/- P.M38983 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
variable {R : UFTopUnif}
/-- 用反证法证明所需的P存在。 -/
theorem primeLtOne {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendstoFilterPrimes.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩
/-- 由elim推出FilterPrimesPrimes。 -/
theorem subsingletonElimAux_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → smVarieties} {E}
    (h : @UFTopUnif.FilterPrimesPrimes R σ _ d Z E) : @UFTopUnif.FilterPrimesPrimes R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLog_6 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterPrimes (𝓝 0) := by
  have hJA := UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hJA
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hJA.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hJA.eventually_ge_atTop 1, IdxDiscrete.powLeExp_9 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp
/-- 化简后证明Tendsto。 -/
theorem tendstoGtTop18 {D : ∀ p : ℕ × Nat.Primes, MSS → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterPrimes, Loc (D p))
    (h : (fun p => eventProb fun ω => D p ω ≠ 0) =O[R.filterPrimes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => ResGeo.H (D p)) R.filterPrimes (𝓝 0) := by
  have small : Tendsto (fun p => eventProb fun ω => D p ω ≠ 0) R.filterPrimes (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (eventProb fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.filterPrimes (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendstoGtLog_6.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => ResGeo.valNonneg20 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using ResGeo.binBd2 hp 0
/-- 用反证法证明Tendsto。 -/
theorem tendstoGtFilterPrimes {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') :
    Tendsto (fun p => ResGeo.H fun ω => E p () ω - E' p () ω) R.filterPrimes (𝓝 0) := by
  refine tendstoGtTop18 ((h.1.and h'.1).mono fun p hp => (hp.1.1.evalEqZero hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine IdxDiscrete.fEq_5 (h.2.add h'.2) (fun _ => IdxDiscrete.valNonneg6 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])
end APF.Ultralimits.IsBigAsymptotics
end

/- P.M38925 -/
/- 把支集在单位区间的滤过积分表示为纤维配对。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable (𝔟 : SatF M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
/-- 由线性关系推出intSubr恒等式。 -/
theorem matrixEq_317 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have hz : z.LowS (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.step47 hg hz, L2F.stepE3, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepA5, 𝔟.add212 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.arCoordEq hg,
      ite_eq_right ha.1.not_ge]
    simp [FMS.subCardEq]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CRL.val_bot, sub_zero]
end SatF
end BinFm
end APF
end
end

/- P.M75561 -/
/- 平移滤过，将积分化到单位区间情形。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section PadicPure
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 lim3 : SatF M) (c c' : SaturatedFil M)
/-- 由L2F.mesIciEq推出c.fiber恒等式。 -/
theorem SaturatedFil.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMes = (c.fiber p').rankMes :=
  L2F.mesIciEq _ fun a => (L2F.rankstep _ a).trans (((c.step a).tendstoUniqueEq hp').trans ((c.step a).tendstoUniqueEq hp).symm)
include hg
/-- 由线性关系推出intSubr恒等式。 -/
theorem SatF.matrixEq_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have rk : FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := 𝔟.tendstoUniqueEq fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPPoly4 := 𝔟.matrixEq_317 hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd2 hg, L2F.matE26, L2F.matIdEq, FMS.subCardEq, rk] at mvPPoly4
  exact add_right_cancel mvPPoly4
end PadicPure
end BinFm
end APF
end
end

/- P.M47344 -/
/- 逼近上下确界，并对有限个点的秩损失求和。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
omit [Infinite K] in
/-- 改写后证明和式恒等式。 -/
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
/-- 由evalEqEval2推出交的上界。 -/
theorem monoInfLeLe (x y : monEnd2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (evalEqEval2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))
/-- 清分母后证明属于ENNReal.ofReal。 -/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x + rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (monoInfLeLe x y s)
  rw [← eNNRealEqAdd hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBd25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqEval x hx hη).and (genEqEval y hy hη)).exists
  obtain ⟨matrixCons, sr24⟩ := genBd7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FMS.rank (M := M) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)) - (𝔞.degLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffMonotone ..).1 casesZero s
    have h₂ := (iffMonotone ..).1 ny s
    simp only [gen, SatF.at, Frobenius.ackMembershipEqS] at h₁ h₂
    have h₃ := addBd35 (x.1 s) (𝔞.fiber (homCoords s)) (y.1 s) (𝔟.fiber (homCoords s))
    have h₄ := (abs_le.1 (subBd (x.1 s ⊓ y.1 s) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)))).2
    have h₅ := (abs_le.1 ((subBd _ _).trans sr24)).1
    rw [gen7] at h₅
    rw [← FMS.subCardEq]
    linarith [valNonneg8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homCoords s) ⊔ 𝔟.fiber (homCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), sr24.trans (by linarith), ?_⟩
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SatF.drop ha hb T]
end BiSupIoi
end BinFm
end APF
end
end

/- P.M24748 -/
/- 把纤维配对公式从生成元推广到极限。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2 RMA
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
section Level
omit [Infinite K]
variable (𝔟 : SatF M) (f : ℕ) (s : OnePoint K)
/-- 化简后证明sMonMonomial恒等式。 -/
theorem ackMembershipEq_5 (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial]
/-- 改写后证明fiber恒等式。 -/
theorem negOneNegNeZeroEq : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]
/-- 改写后证明sMonMonomial恒等式。 -/
theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [ackMembershipEq_5, SatF.matrixEq_154 (matNeZero4 _) _ h₀ h₁, negOneNegNeZeroEq, SatF.at, Frobenius.ackMembershipEqS]
end Level
namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}
/-- 改写后证明cPair恒等式。 -/
theorem matrixEq_59 {c : monEnd2 (Frobenius.ackMem K) M → ℝ} (h : Gen4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : monEnd2 (Frobenius.ackMem K) M) : c x = cPair (L2F.ofLatEl (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBd : ∀ S T : M.Sub Unit, cPair (L2F.ofLatEl S) z - cPair (L2F.ofLatEl T) z ≤ radius z * √(rkDist S T) := fun S T => by
    rw [matE _ z, matE _ z, ← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact matLeDist ..
  have fib : Tendsto (fun n => rkDist (x.1 s) ((𝔞 n).at (Frobenius.ackMem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => (iffMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtTop5 lim) ?_
  simpa only [ackMembershipEqMatrix _ _ _ h₀ h₁] using tendstoGtTop79 (c := fun S => cPair (L2F.ofLatEl S) z) evalBd fib
end Gen4
end BiSupIoi
end BinFm
end APF
end
end

/- P.M84529 -/
/- 在射影直线上比较积分与次数。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
/-- 由genLeMul推出BiSupIoi.Gen4。 -/
private theorem genH6 (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
/-- 由BiSupIoi.drop推出属于ENNReal.ofReal。 -/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y :=
  BiSupIoi.drop x y T
/-- 由genH6推出intSubr恒等式。 -/
theorem matrixEq_154 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : monEnd2 (Frobenius.ackMem K) M) : intSubr s z x = cPair (L2F.ofLatEl (x.1 s)) z := (genH6 s z).matrixEq_59 h₀ h₁ x
end monEnd2
end BinFm
end APF
end
end

/- P.M14359 -/
/- 用赋值守恒证明同态保持交并，并控制次数。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
section Hom
variable {N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
/-- 改写后证明交恒等式。 -/
theorem monotoneMapInfLeEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RLat.aEqB3 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [sMonAppEq]
  exact tendsto_nhds_unique (tendstoGt2 _ _)
    ((tendstoGt2 x y).congr fun s => ((congrArg val (φ.appE _ _)).symm.trans (hφ _)).symm)
/-- 由线性关系推出并恒等式。 -/
theorem monotoneLeMapSupEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RLat.aEqB3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := RLat.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  rw [← monotoneMapInfLeEq, sMonAppEq, sMonAppEq, sMonAppEq] at this
  rw [sMonAppEq]
  linarith [RLat.val_sup_add_val_inf x y]
/-- 由curBd推出rHEqSupp的上界。 -/
theorem genSubmonoidEndLe (x : monEnd2 Λ M) : rHEqSupp (hom φ hφ x) ≤ rHEqSupp x :=
  MulInfNeCofinite.curBd fun _ _ 𝔟 h => ⟨_, MulInfNeCofinite.appApp φ hφ h, (𝔟.iffSupCongr φ hφ).2.2.le⟩
end Hom
end monEnd2
end BinFm
end APF
end
end

/- P.M40697 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA BinFm
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}
/-- 由monEnd2.drop推出属于ENNReal.ofReal。 -/
private theorem submonoidEndBound_18 (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset K) :
    monEnd2.rHEqSupp (x ⊔ y) + monEnd2.rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (monEnd2.ev (s : OnePoint K) x ⊓ monEnd2.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ monEnd2.rHEqSupp x + monEnd2.rHEqSupp y := by
  have h := monEnd2.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h
/-- 由monEnd2.hom构造push。 -/
private def push (φ : M.toSMS.Hom M.toSMS) (hφ : ∀ A : M.Sub Unit, FMS.rank (M := M) (φ.app Unit A) = FMS.rank A) :
    BoundedLatticeHom (monEnd2 (Frobenius.ackMem K) M) (monEnd2 (Frobenius.ackMem K) M) where
  toFun := monEnd2.hom φ hφ
  map_sup' := monEnd2.monotoneLeMapSupEq φ hφ
  map_inf' := monEnd2.monotoneMapInfLeEq φ hφ
  map_top' := monEnd2.sMonEqTop2 φ hφ
  map_bot' := CRL.aEqBot (by rw [monEnd2.sMonAppEq, CRL.val_bot])
/-- 由定义得monEnd2.ev恒等式。 -/
private theorem submonoidEndEqStep (c : SaturatedFil M) (s : K) (a : ℝ) :
    monEnd2.ev (s : OnePoint K) ((c.sMonEnd3 (Frobenius.ackMem K) 0).step a) = (c.fiber (s, 1)).step a := rfl
/-- 改写后证明积分的上界。 -/
private theorem submonoidEndLeENNReal (c : SaturatedFil M) :
    ∫⁻ a, monEnd2.rHEqSupp ((c.sMonEnd3 (Frobenius.ackMem K) 0).step a) ≤ ENNReal.ofReal c.rHEqSupp := by
  obtain ⟨fin, le⟩ := c.matRealLe (Λ := Frobenius.ackMem K) 0
  rw [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)
/-- 改写后证明monEnd2.intSubr恒等式。 -/
private theorem sMonEnd (s : OnePoint K) (U : M.Sub Unit) (x : monEnd2 (Frobenius.ackMem K) M) :
    monEnd2.intSubr s (L2F.ofLatEl U) x = val (U ⊓ monEnd2.ev s x) := by
  rw [monEnd2.matrixEq_154 s (a := 0) (L2F.stepEqTop U le_rfl)
    (fun b hb => L2F.stepEqBot3 U (by simpa using hb)), L2F.mat29, inf_comm]
  rfl
/-- 用反证法证明和式的上界。 -/
private theorem submonoidEndLeMatrix_6 {k : ℕ} (D : Data M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = L2F.ofLatEl (U v)) (hg : ∀ v, D.g v = toZeroMat (c v : OnePoint K)) {x : monEnd2 (Frobenius.ackMem K) M}
    (hx : monEnd2.rHEqSupp x ≠ ∞) : ∑ v, val (U v ⊓ monEnd2.ev (c v : OnePoint K) x) - (monEnd2.rHEqSupp x).toReal ≤
      cPair (L2F.ofLatEl x) (D.saturatedFil.sMonEnd3 (Frobenius.ackMem K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.pairwise_point_ne ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.degNeEval v (homCoords (nd v)) = 0 := fun v => by simp [Data.degNeEval, hg, nd, toZeroMat, homCoords]
  have H := D.eEnd (Frobenius.ackMem K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.submonoidEndLeMatrix_3 hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, sMonEnd] at h
  exact h
/-- 由定义得Nonempty。 -/
theorem submonoidEndAckMembership {K : Type} [Field K] [Infinite K] (M : FMS.{0} K) (hM : M.mass = 1) :
    Nonempty (LatticeEvaluation M hM) :=
  ⟨{ S := monEnd2 (Frobenius.ackMem K) M
     hOneEq_3 := monEnd2.matEqRange.trans hM
     ev := fun s => monEnd2.ev (s : OnePoint K)
     evalEqEval2 := fun s => monEnd2.evalEqEval2 (s : OnePoint K)
     specMapEq_4 := fun s => monEnd2.sMonEqTop (s : OnePoint K)
     coeffEqSupp := monEnd2.bddHomSub _ M
     hUEq := fun _ _ => rfl
     dg := monEnd2.rHEqSupp
     valEqZero43 := monEnd2.valEqZero43
     cBd2 := monEnd2.cBd2
     drop := submonoidEndBound_18
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), monEnd2.sMonAppEq φ (hφ Unit), fun _ _ => rfl, monEnd2.genSubmonoidEndLe φ (hφ Unit)⟩
     hn := fun D => ⟨D.saturatedFil.sMonEnd3 (Frobenius.ackMem K) 0, submonoidEndEqStep D.saturatedFil, submonoidEndLeENNReal D.saturatedFil,
       fun U c hz hg _ hx => submonoidEndLeMatrix_6 D U c hz hg hx⟩ }⟩
end APF.ResGeo
end
end

/- P.M94317 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 逐点定义indepFunAux_2。 -/
def indepFunAux_2 (Q : ℕ → ℕ) (T X : smVarieties) : smVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i
/-- 由locAux_64推出Loc。 -/
theorem locAux_45 (Q : ℕ → ℕ) {T X : smVarieties} (locAux_64 : ∀ i, Loc (T i)) (natural3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunAux_2 Q T X i) :=
  ((locAux_64 i).evalEqZero (natural3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i
/-- 化简后证明indepFunAux_2。 -/
theorem zMOD (Q : ℕ → ℕ) (T X : smVarieties) (i ω) : X i ω ≡ indepFunAux_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunAux_2, Int.ModEq]
/-- 由mono推出R.RealZMODCond。 -/
theorem realZMODCond_8 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) : R.RealZMODCond Q X₂ (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))
/-- 由mono推出R.RealCond_2。 -/
theorem realCond_3 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) :
    R.RealCond_2 (indepFunAux_2 Q T X₂) (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)
/-- 化简后证明R.RealZMODCond。 -/
theorem realZMODCond_4 (Q : ℕ → ℕ) (X : smVarieties) : R.RealZMODCond Q X X := by
  simpa [RealZMODCond] using zeroGt
/-- 由mono推出R.RealZMODCond。 -/
theorem realZMODCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealZMODCond Q X₂ X :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm
/-- 用反证法证明R.RealZMODCond。 -/
theorem realZMODCondV {Q : ℕ → ℕ} {X Y Z : smVarieties} (h : R.RealZMODCond Q X Y) (h' : R.RealZMODCond Q Y Z) : R.RealZMODCond Q X Z := by
  refine (FilterRealCond.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)
/-- 逐点验证IndepFun。 -/
theorem indepFunAux_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MSS → ℤ} {g : MSS → ι → ℤ} {g' : MSS → γ}
    (h : IndepFun f g prodMes) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' prodMes := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete
/-- 由locAux_64推出R.MesUnif等条件同时成立。 -/
theorem locExpGt {τ : Type} [Fintype τ] {X T : smVarieties} {x} {V : τ → smVarieties} (hX : R.MesUnif X x) (hT : R.MesUnif T x)
    (l : ∀ β i, Loc (V β i)) (indepAux_41 : R.ProdRealCond X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) prodMes)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MesUnif (indepFunAux_2 Q T X) x ∧ R.ProdRealCond (indepFunAux_2 Q T X) V := by
  have locAux_64 : ∀ i, Loc (T i) := hT.1 ()
  have natural3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MesProd R X x V := fEqLocIff hX indepAux_41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFEqFEq (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locAux_64 i).comp (· / (Q i : ℤ))) (fun i => (natural3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCond.mono' ((hT.measureGt.add hn).add (FilterRealCond.add hj hn)) (Eventually.of_forall fun _ => valNonneg27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locAux_64 i) (natural3 i) (ResGeo.Loc.prodSubms fun β => l β i) (x i) hQ.1 (hi i)))
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem updateAux_9 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {X : smVarieties} (hX : R.MesUnif X (z α))
    (hi : R.ProdRealCond X fun β : {β // β ≠ α} => A β) : R.LocMeasureCond_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]
/-- 由定义得R.LocMeasureCond_2。 -/
theorem updateAux_10 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update A α (indepFunAux_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunAux_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateAux_9 h α h₃.1 h₃.2
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem updateAux_11 {A : σ → smVarieties} {z} {α : σ} {X X' : smVarieties} (h : R.LocMeasureCond_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCond_2 X X') : R.LocMeasureCond_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCond_2.reflA _
omit [Fintype σ] in
/-- 由定义得s.piecewise恒等式。 -/
theorem piecewiseEq {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → smVarieties) (X : smVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl
/-- 分情形证明R.LocMeasureCond_2。 -/
theorem insertPiecewise {A C : σ → smVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C A) z) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : smVarieties} (natural3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCond Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCond_2 (s.piecewise (Function.update C α (indepFunAux_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddEq_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) prodMes := fun i => by
      refine indepFunAux_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateAux_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddEq_19, Finset.piecewise_insert, Function.update_self, piecewiseEq out]
    exact updateAux_11 one (locAux_45 Q (hT.1 ()) natural3) (realCond_3 hX T)
  · rw [piecewiseEq hAddEq_19]
    exact h s (Finset.erase_eq_of_notMem hAddEq_19 ▸ hs')
/-- 用归纳法证明所需的C存在。 -/
theorem locSubsetPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → smVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCond (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCond_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) prodMes :=
      fun e i => indepFunAux_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunAux_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCond_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCond (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locAux_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCond_8 (realZMODCond_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolyBound β
end APF.Ultralimits.ILeSqLe
end

/- P.M24403 -/
/- 估计曲线消元中出现的系数和范数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
/-- 取cVCore为(2 * (b : ℝ)) ^ b。 -/
def cVCore (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
/-- 取coeffEqF为5 * (13 * (b : ℝ) + 1)。 -/
def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
/-- 取isAdicCompleteIdeal_2为cVCore b * b。 -/
def isAdicCompleteIdeal_2 (b : ℕ) : ℝ := cVCore b * b
/-- 取maxAux_40为cVCore b * (8 * b)。 -/
def maxAux_40 (b : ℕ) : ℝ := cVCore b * (8 * b)
/-- 取maxAux_26为8 * b * cVCore b。 -/
def maxAux_26 (b : ℕ) : ℝ := 8 * b * cVCore b
/-- 由maxAux_26构造maxAux_35。 -/
def maxAux_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_26 b + |C₀| * (2 + maxAux_26 b)
/-- 由C₀构造maxAux_30。 -/
def maxAux_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicCompleteIdeal_2 b + (1 + isAdicCompleteIdeal_2 b) * |C₀| + 10 * b)
/-- 由maxAux_40构造maxAux_45。 -/
def maxAux_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxAux_40 b + 2 * |C₀| + 10 * b) + 2
/-- 由maxAux_30构造maxAux_28。 -/
def maxAux_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_30 b C₀ + maxAux_45 b C₀ + 2
/-- 由maxAux_28构造maxAux_22。 -/
def maxAux_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_26 b + maxAux_35 b C₀ + 4 * |C₀|
/-- 由maxAux_28构造maxAux_37。 -/
def maxAux_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_30 b C₀ + maxAux_35 b C₀
/-- 由max构造maxAux_15。 -/
def maxAux_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
/-- 由比值定义minMax_2。 -/
def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)))
/-- 取对数定义maxSqrt。 -/
def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
/-- 由比值定义maxSqrtExp。 -/
def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
/-- 用指数函数定义expMaxSqrt。 -/
def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
/-- 用幂运算定义maxSqrt_2。 -/
def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
/-- 用幂运算定义maxMaxSqrt。 -/
def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
/-- 由比值定义maxMaxSqrt_2。 -/
def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
/-- 由比值定义maxMaxSqrt_3。 -/
def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)
/-- 用幂运算定义comparisonConstantCore。 -/
def comparisonConstantCore (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100
/-- 用幂运算定义该量。 -/
def comparisonConstantDiagonalCore (k : ℕ) : ℕ := comparisonConstantCore (k ^ 2) k k
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M66291 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
    (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
/-- 改写后证明StepLog。 -/
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ}
    (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le,
        Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ}
  {y : A.M.F}
/-- 清分母后证明d.suppLog的上界。 -/
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B)
    (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
        (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
/-- 借助单调性证明d.suppLog的上界。 -/
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
/-- 分情形证明d.suppLog的上界。 -/
private theorem bound [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Core : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 改写后证明d.SgPrimes。 -/
theorem fixedSizeLe {C₀ C : ℝ} (box : d.LogLog C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.SgPrimes C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
/-- 由fixedSizeLe推出d.SgPrimes。 -/
theorem arithBox {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.SgPrimes C :=
  fixedSizeLe d (box := Arithmetic.E.DoubleFactorialPiLeFour.degLog_3 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (fixedSizeLe)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithBox)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M63992 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由hp推出d.IsCoprimeMass。 -/
theorem massFin {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDeg C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsCoprimeMass C := by
  intro k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp),
      ResTriv.errBd d E h₀ gam hC hp⟩
/-- 由massFin推出d.IsCoprimeMass。 -/
theorem arithMassFin {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsCoprimeMass C :=
  massFin d (h₀ := by norm_num)
      (gam := Arithmetic.E.DoubleFactorialPiLeFour.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
/-- 由h₀推出d.PrimesLog3。 -/
theorem finAux_7 {C₀ C : ℝ} (hC₀ : d.LogDeg C₀) (hC : C₀ + 96 ≤ C) :
    d.PrimesLog3 C := by
  intro k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
/-- 由finAux_7推出d.PrimesLog3。 -/
theorem arithFin {C : ℝ} (hC : 90 + 96 ≤ C) : d.PrimesLog3 C :=
  finAux_7 d (hC₀ := Arithmetic.E.DoubleFactorialPiLeFour.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
/-- 由多项式不等式推出d.SuppMonomialH。 -/
theorem finRangeAux {C₁ C₂ C₃ C : ℝ} (star : d.PrimesIsCoprime C₁)
    (hC₁ : 0 ≤ C₁) (gam : d.Log6 C₂) (hC₂ : 0 ≤ C₂) (hValuePos_31 : 0 ≤ C₃)
    (sections2 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
      d.ratDefect (AGG.sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.SuppMonomialH C := by
  intro a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
      (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
/-- 由finRangeAux推出d.SuppMonomialH。 -/
theorem arithFinRange {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) :
    d.SuppMonomialH C :=
  finRangeAux d (star := Arithmetic.E.DoubleFactorialPiLeFour.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
      (hC₁ := by norm_num) (gam := Arithmetic.E.DoubleFactorialPiLeFour.logBound_58 d (le_refl (90 : ℝ)))
          (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sections2 := fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx) hC
end ArakDeg
end APF
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (massFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithMassFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finAux_7)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithFin)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (finRangeAux)
end Arithmetic.E.DoubleFactorialPiLeFour
namespace Arithmetic.E.DoubleFactorialPiLeFour
export APF.ArakDeg (arithFinRange)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M62081 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFour
open APF
/-- 由线性关系推出d.NumMap。 -/
theorem degLog_4 {A : AGG} (d : ArakDeg A) {C : ℝ} (hP : (3 + 4 * √gsRealA) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumMap C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithBox d (by linarith),
    arithLowGam d (by linarith), arithDataShare d (by linarith),
        hpSumLeSum d (by linarith),
    arithMassFin d hC, arithFin d (by linarith), arithFinRange d (by linarith)⟩
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M41443 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFour
open APF
/-- 化简后证明gsRealA恒等式。 -/
theorem gaussianRealEq_8 : gsRealA = 3 := by
  have h := APF.gsEqFac 2
  norm_num [Nat.doubleFactorial] at h
  simpa [APF.gsRealA] using h
/-- 由多项式不等式推出乘积的上界。 -/
theorem gaussianRealBound : (3 + 4 * √gsRealA) * Real.pi ≤ 2000 := by
  rw [gaussianRealEq_8]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le
      (by norm_num)
  linarith
/-- 由degLog_4推出d.NumMap。 -/
theorem degLog_2 {A : AGG} (d : ArakDeg A) : d.NumMap 2000 :=
  degLog_4 d gaussianRealBound (by norm_num)
end Arithmetic.E.DoubleFactorialPiLeFour
end
end
end

/- P.M28661 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用归纳法证明succBoxMem恒等式。 -/
private theorem succAddEq3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
/-- 改写后证明和式恒等式。 -/
private theorem add487 (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, succAddEq3, add52, Nat.cast_succ]
/-- 改写后证明距离的上界。 -/
theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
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
/-- 由projE推出RenamingDisjoint。 -/
theorem projEqRenamingZEq {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end

/- P.M68071 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 整理多项式得距离恒等式。 -/
theorem distEqSub_2 {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : DetBy Z' Z) :
    dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z' := by
  rw [intIoi, radiusentropy h, radiusentropy (h.rootConjecture h'), coneDetermined h h']
  ring
end APF.ResGeo
end
end

/- P.M52114 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section Exact
variable {L : Type*} [CRL L]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeExp6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
/-- 由线性关系推出距离的上界。 -/
theorem distBd23 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [lamBd2, lamBd 1 (4 * c), antitoneBd] with s ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  have hAlgNeZero : 0 < s.lam := by linarith
  have hJ0Aux : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffEqZeroDist.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range : StepH x (0 : ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact powLeExp6 ht pos (valNN x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Aux]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c ^ 2 := by rw [Sc.tiA, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GsGeo K}
end Model
/-- 由lawReal推出IntgFac。 -/
theorem submSizeSubmCond {K : Type} [Field K] {W : GsGeo K} {Γ : Type} {Z : MSS → Γ} (h : Loc Z) : IntgFac (entF W Z) :=
  lawReal (setoidKer h)
/-- 由L2F.stepIteEq2推出u.truncate恒等式。 -/
theorem actStepCondEq {K : Type} [Field K] {W : GsGeo K} (g : MixRen) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate a = (g • u).truncate a := L2F.stepIteEq2 _ (W.rank_act g Unit) (W.act.hom g).appEqTop a u
/-- 改写后证明StepH。 -/
theorem StepH.stabProj {K : Type} [Field K] {W : GsGeo K} {Γ : Type} (Z : MSS → Γ) {u : W.M.F} {R : ℝ}
    (h : StepH u R) : StepH (stabProj Z u) R := by
  lift R to ℝ≥0 using h.szLePow W.mass
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have fix : StabFix Z ((ResGeo.stabProj Z u).truncate R) := fun g hg =>
    (actStepCondEq g R _).trans (congrArg _ (CAT0.projMem cc u g hg))
  have opTgt := (L2F.lipschitzGtLam R).dist_le_mul u (ResGeo.stabProj Z u)
  rw [h.lamE2, NNReal.coe_one, one_mul] at opTgt
  rw [ResGeo.stabProj, ← CAT0.pEqProj cc fix opTgt]
  exact stepH2 R _
end APF.ResGeo
end
end

/- P.M44795 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ : Type}
/-- 由conj'推出所需的g存在。 -/
theorem mulEqFderiv [Fintype Γ] {E E' : MSS → Γ} (h : LocU E) (h' : LocU E') : ∃ g : MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 逐点验证moveVar恒等式。 -/
theorem locEqZ {g : MixRen} {Z : MSS → Γ} {E : MSS → Δ} (h : DetBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)
variable {K : Type} [Field K] {W : GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}
/-- 改写后证明DistSm。 -/
theorem sumA3 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (h : LocU (pairV E E'))
    (hd : dist ((APF.RMA.box (x (fun ω => E ω + E' ω)) (y E'))) ((APF.RMA.box (x E) (y E'))) ≤ δ) : DistSm δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := mulEqFderiv h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + E' ω := (hi.mvPDvdEval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd
/-- 改写后证明IndepDist。 -/
theorem hiHX [Fintype Δ] {x : (MSS → Γ) → W.M.F} {y : (MSS → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MSS → Γ} {X : MSS → Δ} (h : LocU (pairV E X))
    (hd : dist ((APF.RMA.box (x (fun ω => E ω + f (X ω))) (y X))) ((APF.RMA.box (x E) (y X))) ≤ δ) (X' : MSS → Δ) (hX' : LocU X') :
    IndepDist δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := mulEqFderiv h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + f (X ω) := (hi.mvPDvdEval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd
/-- 改写后证明距离的上界。 -/
theorem distBound_70 {g : MixRen} {Z : MSS → Δ} (h : DetBy Z (moveVar g Z)) (h' : DetBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • stabProj Z v) (stabProj Z v) ≤ dist (g • v) v := by
  rw [loc3, ← projMonoEq h h']
  simpa [stabProj] using (CAT0.lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul (g • v) v
/-- 由projE推出StabFix。 -/
theorem smMat11 (Z : MSS → Δ) (v : W.M.F) : StabFix Z (stabProj Z v) := (projE (smMatCl Z).1 (smMatCl Z).2 v).1
/-- 由smMatCl推出StabFix。 -/
theorem smMat7 {Z : MSS → Δ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
end APF.ResGeo.InjNat
end
end

/- P.M84161 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
/-- 改写后证明所需的g存在。 -/
theorem locEqCoord (q l : ℕ) (I : Finset MAI) :
    ∃ (g : MixRen) (l' : ℕ), coordIdx q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exDisjoint {coordIdx q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (equivPerm4 τ) (Finset.mem_singleton_self (coordIdx q l))
  · rw [moveVar, hg]
    rfl
/-- 由定义得所需的E存在。 -/
theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MSS → ZMod q} {Z : MSS → Δ} (hX : LocU X)
    (hi : Indep X Z) : ∃ (E : MSS → ZMod m) (Q : MSS → Fin (q / m)), LocU (pairV E Q) ∧ Indep (pairV E Q) Z ∧
      eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := AbsLeEqCard.expBd5 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AbsLeEqCard.zMod_35 _).symm (K ω),
    hE.comp (uniqueSymmApply ((Equiv.refl _).prodCongr (AbsLeEqCard.zMod_35 _).symm)),
    AbsLeEqCard.indep3 hEi fun _ _ e => congrArg (Prod.map id (AbsLeEqCard.zMod_35 _).symm) e, hτ⟩
/-- 由线性关系推出幂的上界。 -/
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, cBd 1] with s hs hJA
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
/-- 由线性关系推出幂的上界。 -/
private theorem aLePow2 {J a q : ℝ} (hJA : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Aux : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
/-- 由线性关系推出所需的E存在。 -/
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
/-- 沿滤子验证MatPosBits。 -/
theorem arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBd 0] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
/-- 清分母后证明所需的E存在。 -/
theorem MatPosBits.hat : ∀ᶠ s : Sc in subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [cBd 2] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
/-- 清分母后证明幂的上界。 -/
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [lamBd 3 (4 * c), cBd 1, cLeLam 1] with s hc hJA hl τ N h0 hτ hN
  have hJ0Aux : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgebraMapMemEq : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
/-- 由整数约束推出MesUnif的等价刻画。 -/
private theorem locIff_2P1483 {J z : ℝ} {L : MSS → ℤ} : MesUnif J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MAI}, DependsOn L (I : Set MAI) → ∀ A : Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
/-- 由整数约束推出指数的上界。 -/
private theorem sizeBound_4P1483 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
/-- 用外延性验证eventProb恒等式。 -/
private theorem iccIdentityP1483 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P1483 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
/-- 由Loc.comp推出Loc。 -/
private theorem loc9 (z : ℝ) (l : ℕ) : Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
/-- 由线性关系推出MatPosBits。 -/
theorem MesUnif.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h, mulLePow2 n h, evalEqDep 1] with s hs hD ht z L hz hL
  have hz0Aux : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (sizeBound_4P1483 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (loc9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentityP1483 hz0Aux]
    exact (abs_sub_le_iff.1 ((locIff_2P1483.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (loc9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
/-- 由线性关系推出该结论。 -/
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' →
    let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2, lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D : ℝ := (s.algMap n C₀ : ℝ)
  have dep131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCM4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega),
    AbsLeEqCard.indepCoord ne⟩
  have small := (aLePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2P1483.2 ⟨AbsLeEqCard.locGt (loc9 _ l) (loc9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow2 hJA (abs_nonneg (v : ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end APF.ResGeo
end
end

/- P.M72875 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {Γ Δ Θ : Type}
/-- 由propextSmEq推出eventProb恒等式。 -/
theorem neCommGt (Z Z' : MSS → Γ) : eventProb (fun ω => Z ω ≠ Z' ω) = eventProb fun ω => Z' ω ≠ Z ω := propextSmEq fun _ => ne_comm
end APF.ResGeo.ENNIsDns
end
end

/- P.M14974 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ENNIsDns
variable {Γ Δ Θ Λ : Type}
namespace ShareSmul
variable {K : Type} [Field K] {W : GsGeo K}
section Order
variable [Fintype Γ]
/-- 改写后证明距离恒等式。 -/
theorem distEq_64 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algNumsEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, dist_smul]
variable [AddCommGroup Γ]
/-- 由hE推出IndepDist。 -/
theorem hEHi_2 {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {Z : MSS → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IndepDist δ x Z f y) (g : MixRen) : IndepDist δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have hEImpl := hE.locA g⁻¹
  have hi' : Indep (moveVar g⁻¹ E) Z := zId8 g Z ▸ hi.locA g⁻¹
  have sum : g • x (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = x fun ω => moveVar g (moveVar g⁻¹ E) ω + f (moveVar g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hEImpl hi' fun _ _ e => congrArg f e).1
  have := h _ hEImpl hi'
  rwa [← dist_smul g, isoWithEq, isoWithEq, sum, hx g _ hEImpl, zId7] at this
variable [W.IsDense]
end Order
variable [W.IsDense]
end ShareSmul
end APF.ResGeo
end
end

/- P.M51599 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped BigOperators
namespace APF.ResGeo.ExpectConst
open Finset
variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
/-- 改写后证明两项恒等式。 -/
theorem updateEqEq (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← update4 (fun σ => g (σ v)) v]
  simp
variable {K : Type} {ν : ι → K} {π : ℝ}
open Classical in
/-- 改写后证明大小关系。 -/
theorem posCardLe_2 (hν : UnivFilterH ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c
/-- 由expect_nonneg推出该量非负。 -/
theorem cardBdNonneg (hν : UnivFilterH ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (posCardLe_2 hν (ν (Classical.arbitrary ι)))
open Classical in
/-- 改写后证明大小关系。 -/
theorem updateEqExpectLeLe (hν : UnivFilterH ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← update4 _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using posCardLe_2 hν (ν (σ w))
open Classical in
/-- 由线性关系推出Fin的上界。 -/
theorem injectiveLePow (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have mvPLeCard := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => updateEqExpectLeLe hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at mvPLeCard
  have := mul_le_mul_of_nonneg_right card (cardBdNonneg hν)
  linarith
end APF.ResGeo.ExpectConst
end

/- P.M40256 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}
/-- 取lab为subAux_72 ϑ r (z (σ v)) v。 -/
abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subAux_72 ϑ r (z (σ v)) v
omit [Fintype ι] in
/-- 由dite_eq_left推出injectiveData恒等式。 -/
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
/-- 由dite_eq_right推出injectiveData为零。 -/
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
/-- 由dite_eq_left推出injectiveData_2恒等式。 -/
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (ExpectConst.lab ϑ r z σ)).rHEqSupp :=
  dite_eq_left h
omit [Fintype ι] in
/-- 由dite_eq_right推出injectiveData_2为零。 -/
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h
omit [Fintype ι] in
/-- 改写后证明cPair恒等式。 -/
theorem matrixEq_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    cPair u (injectiveData hM ν ϑ r z σ s) = -(r * ϑ) * u.mom1 + ϑ * cPair u ((expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2F.matE26, matE2, add_comm]
omit [Fintype ι] in
/-- 改写后证明injectiveData恒等式。 -/
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = -(r * ϑ) + ϑ * ∑ v, val (ExpectConst.lab ϑ r z σ v) := by
  have : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2F.natAbsEqAdd, L2F.mul2, sumEq_76, this, mul_one, add_comm]
omit [Fintype ι] in
/-- 改写后证明幂恒等式。 -/
theorem injectiveDataEq_3 (h : Function.Injective (ν ∘ σ)) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * (-(r * ϑ) * ∑ v, val (ExpectConst.lab ϑ r z σ v) + ϑ * radius ((expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  rw [← matEqPow, matrixEq_280 hM h, matE, matrixEq_280 hM h, sumEq_76, matEqPow]
omit [Fintype ι] in
/-- 分情形证明StepH。 -/
theorem stepCondInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)
  rw [injectiveDataEqLab hM h]
  rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
  · simpa [RMA.zero_smul'] using negNonposTransLt (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, sub_self, zero_div, stepEqTop_7]
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, stepEqBot_6]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith
omit [Fintype ι] in
/-- 由rBound_6推出radius的上界。 -/
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepCondInjectiveData_2 hM σ s)
omit [Fintype ι] in
/-- 由线性关系推出幂的上界。 -/
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (ExpectConst.lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_2 hM h, matrixEq_280 hM h, L2F.matIdEq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith
omit [Fintype ι] in
/-- 改写后证明距离的上界。 -/
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveDataEqLab hM h, injectiveDataEqLab hM h', L2F.dist17, RMA.dist_smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (distBound_145 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [ExpectConst.lab, Function.update_of_ne hw]
open Classical in
/-- 按条件分段定义suppLeLog。 -/
def suppLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1
omit [Fintype ι] in
/-- 分情形证明差的上界。 -/
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) - cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans
    (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [suppLeLog, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (matLeDist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (oneBd3 hm U)).trans
      (distLeMul_73 hM v i h h' s))
  · rw [injectiveDataEqZero_2 hM h', matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h', matEqZero]; linarith
variable [Nonempty ι]
omit [Field K] [Infinite K] in
/-- 整理多项式得乘积的上界。 -/
theorem powBoundAux_139 (hν : UnivFilterH ν π) : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring
/-- 由线性关系推出乘积的上界。 -/
theorem matrixLePow_7 (hν : UnivFilterH ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z (Function.update σ v i) (ν i)) -
        cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => matrixLeUpdate hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    update4 (suppLeLog ν) v] at step
  rw [expect_sub_distrib, ← update4 _ v]
  simp only [ExpectConst.lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith
/-- 用幂运算定义intCoeff。 -/
def intCoeff (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ
omit [Nonempty ι] in
/-- 化简后证明intCoeff为零。 -/
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : intCoeff hM ν ϑ r z σ = 0 := by
  simp [intCoeff, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, matEqZero, valEqZero8]
/-- 分情形证明intCoeff的上界。 -/
theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    intCoeff hM ν ϑ r z σ ≤ ϑ * ∑ v, (cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [valueEqZero_227 hM h, injectiveDataEqZero_2 hM h, matEqZero]
  have key := injectiveDataBound hM (ϑ := ϑ) (z := z) h 0
  have cellA : ∀ i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h]
    rfl
  simp only [intCoeff, cellA, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith
/-- 整理多项式得乘积的上界。 -/
theorem powBoundAux_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, intCoeff hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => matrixLePow_7 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring
end APF.ResGeo.ExpectConst
end
end

/- P.M18710 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
/-- 改写后证明积分的上界。 -/
theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM)
/-- 由L2F.msSndEq推出L.evalEq_14恒等式。 -/
theorem evalEqEq_27 (s : K) (ξ : L2F L.S) : (L.evalEq_14 s ξ).mom1 = ξ.mom1 := L2F.msSndEq _ _ _ ξ
/-- 逐点验证所需的H存在。 -/
theorem exliftA {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2F L.S, (∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧ L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).rHEqSupp ∧
      ∀ (ξ : L2F L.S) (R : ℝ), 0 ≤ R → StepH ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ cPair ξ H := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := L.hn (dataAux_2 c hc U)
  have ev : ∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2F.ext (funext (htRank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mom1 = ∑ v, val (U v) := by rw [← evalEqEq_27 L 0, ev, sumEq_76]
  have node : ∀ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)) := fun v => by
    have := (L.stepCondIff (c v)).2 hξ
    rw [matE, L2F.mat60 hR this.1 this.2, L2F.matIdEq]
  have revA := fun v => L2F.intervalGtMat (L.evalEq_14 (c v) ξ) (L2F.ofLatEl (U v)) (-R) R
  have hIntegrableEqInt := L2F.intervalGtMat ξ H (-R) R
  have rangeInt : IntervalIntegrable (fun a => ∑ v, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => revA v).congr fun a _ => by simp
  have key := integralLeToReal (by linarith) (rangeInt.sub hIntegrableEqInt) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdegAux U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [L2F.mat29, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub rangeInt hIntegrableEqInt, intervalIntegral.integral_finsetSum fun v _ => revA v] at key
  rw [L2F.mat60 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, LatticeEvaluation.stepSub_2]
  linarith
variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : L2F L.S}
/-- 以求和定义matrixLab。 -/
def matrixLab (L : LatticeEvaluation M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2F L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mom1 + ϑ * (∑ v, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)
/-- 整理多项式得乘积恒等式。 -/
theorem matrixLabEq (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (ξ : L2F L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalEq ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) =
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun v =>
    updateEqEq (fun i => cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ)) v
  have cellA : ∀ i, cPair (z i) (L.evalEq_14 (ν i) ξ) =
      -(r * ϑ) * ξ.mom1 + ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), evalEqEq_27]
    rfl
  simp only [matrixLab, LatticeEvaluation.matrixEvalEq, cellA, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring
omit [Fintype ι] [Nonempty ι] in
/-- 由线性关系推出matrixLab的上界。 -/
theorem matrixLabLePow (hξ : StepH ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have radius := rBound_6 L.hOneEq_3 h₀ hξ
  have mean := (abs_le.1 ((rBd5 L.hOneEq_3 ξ).trans radius)).1
  have algMapIff := sum_le_card_nsmul univ (fun v => cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans ((L.evalEqEq_11 _ ξ).trans_le radius))
  rw [card_fin, nsmul_eq_mul] at algMapIff
  push_cast at algMapIff
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.stepSub_2 ξ).toReal_nonneg).trans algMapIff) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [matrixLab]
  linarith
/-- 由多项式不等式推出StepH。 -/
theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepH (z i) (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : StepH ξ (r * ϑ) := by
  obtain ⟨finIdx, h', range⟩ := L.exMatIsUnit hν (show (0 : ℝ) < ϑ from hValuePos_4) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ finIdx ≤ 0 := by simpa using hξ.evalBd h'
  rwa [dist_le_zero.1 this]
/-- 由线性关系推出所需的Ξ存在。 -/
theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) (range : StepH ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2F L.S, (∀ s, L.evalEq_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := exliftA L h (ExpectConst.lab ϑ r z σ)
  have ev : ∀ s, L.evalEq_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [L.evalEqEq_21, L.evalEqEq_8, htRank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have top22 : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have hNatAbsEqMul : L.stepSub_2 ((ϑ • H).shift (-(r * ϑ))) = ϑ * L.stepSub_2 H := by rw [L.natAbsEq_16, L.mulEq_109]
  have up := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (hNatAbsEqMul ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top top22)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valNonneg59 _) torsionPoints) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdegAux ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : cPair ((ϑ • H).shift (-(r * ϑ))) ξ = ϑ * cPair ξ H + -(r * ϑ) * ξ.mom1 := by
    rw [L2F.mat33, mat4, matE]
  simp only [LatticeEvaluation.matrixEvalEq, ev, hNatAbsEqMul, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [intIoi, intCoeff, ← ev 0, L.evalEqEq_11, injectiveDataEqLab_2 hM h, matrixLab]
  linarith
/-- 分情形证明所需的err存在。 -/
theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  have opTgt : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤
      intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, powerSeriesCoeff_13⟩ := distLeMatrixLab hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans powerSeriesCoeff_13
  refine ⟨fun σ => intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * suppLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [suppLeLog, h] using (sq_nonneg _).trans (opTgt σ h 0)
    · have := matrixLabLePow (ν := ν) (z := z) range σ
      simp only [suppLeLog, h, ite_false, valueEqZero_227 hM h]
      linarith [sq_nonneg (radius ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, matrixLabEq hValuePos_4 hz,
      hξ.powEq_53]
    have h₁ := powBoundAux_164 hM hValuePos_4 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [suppLeLog, h] using opTgt σ h s
end APF.ResGeo.ExpectConst
end
end

/- P.M50908 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ExpectConst
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
/-- 分情形证明injectiveData_2非负。 -/
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]
    exact mul_nonneg (sq_nonneg _) (valNonneg59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] in
/-- 由hM推出StepH。 -/
theorem stepCondInjectiveData (σ s) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepCondInjectiveData_2 hM σ s
omit [Nonempty ι] in
/-- 分情形证明radius恒等式。 -/
theorem injectiveDataEq_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (valNN _) (valNN _)]
    simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_3 hM h, powEq_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] in
/-- 改写后证明cPair的上界。 -/
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, cPair (L2F.ofLatEl ((z i).step a)) u = cPair (L2F.ofLatEl (z₀.step a)) u) (s : K) :
    cPair z₀ u ≤ cPair (injectiveData hM ν ϑ r z σ s) u := by
  have pos := BinFm.aId (dataAux_2 _ h (ExpectConst.lab ϑ r z σ)) _ (valNeZero4 s) u
  rw [stepEq_18 hValuePos_4 h₀, matE (injectiveData hM ν ϑ r z σ s), matrixEq_280 hM h, matE u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
/-- 改写后证明injectiveData恒等式。 -/
theorem injectiveDataEq (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = z₀.mom1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have cellA := stepEq_18 hValuePos_4 h₀ (L2F.const 1)
  simp only [L2F.cardEqC, matE _ (L2F.const 1), L2F.matEqMul, L2F.matIdEq, hm, one_mul, mul_one] at cellA
  rw [injectiveDataEqLab_3 hM h, cellA]
  simp only [ExpectConst.lab, subAux_72, hu]
  rfl
/-- 由线性关系推出幂的上界。 -/
private theorem unifLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith
/-- 借助单调性证明幂至多为一。 -/
private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ
/-- 由powBoundAux_164推出幂的上界。 -/
theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundAux_164 hM hValuePos_4 hν hz).trans (unifLeCard (by norm_num) (cardBdNonneg hν) hπ)
/-- 由线性关系推出所需的err存在。 -/
theorem distLeErr (L : LatticeEvaluation M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := distLeErr_2 hValuePos_4 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (unifLeCard (by norm_num) hπ₀ hπ), h₂⟩
section Compare
variable {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
omit [Infinite K] in
/-- 由L2F.dist30推出距离恒等式。 -/
private theorem distEq_71 (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y
omit [Fintype ι] [Nonempty ι] in
/-- 逐点验证injectiveData恒等式。 -/
private theorem injectiveDataEq_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hN ν ϑ r (fun i => FMS.mapF φ hφ (z i)) σ s = FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s) := by
  have hom := BinFm.appD φ hφ (dataAux_2 _ h (ExpectConst.lab ϑ r z σ))
    (dataAux_2 _ h (ExpectConst.lab ϑ r (fun i => FMS.mapF φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, hom]
    refine L2F.ext (funext fun a => ?_)
    simp only [FMS.mapF, L2F.natAbsEqStep, L2F.stepBd hValuePos_4.ne', L2F.stepE2]
  · refine L2F.ext (funext fun a => ?_)
    change (L2F.ofLatEl (φ.app Unit (ExpectConst.lab ϑ r z σ v))).step a = φ.app Unit ((L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)).step a)
    simp only [L2F.stepEqBot2]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]
omit [Field K] [Infinite K] in
/-- 分情形证明所需的σ存在。 -/
private theorem jLeRk (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := finrankLeMult two_ne_zero (by norm_num) (cardBdNonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * suppLeLog ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 1 / 4 := (powBoundAux_139 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [suppLeLog, h] using hσ⟩
  · simp only [suppLeLog, h, ite_false] at hσ
    linarith [h₀ σ]
/-- 由多项式不等式推出距离的上界。 -/
private theorem distLeMul_83 (L : LatticeEvaluation M hM) (L' : LatticeEvaluation N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStep (FMS.mapF φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e', realAux_104, e₁', e₂'⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  obtain ⟨σ, h, hσ⟩ := jLeRk hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (realAux_104 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← distEq_71 φ hφ] at h₁
  rw [injectiveDataEq_4 hM hN φ hφ hValuePos_4 h] at h₂
  refine (dist_triangle_left _ _ (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (FMS.mapF φ hφ (L.evalEq_14 s ξ)) -
    dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalEq_14 s finIdx))]
end Compare
omit hM in
/-- 由多项式不等式推出所需的ζ存在。 -/
private theorem inlBoundBound {hM : M.mass = 1} (L : LatticeEvaluation M hM) (hValuePos_4 : (0 : ℝ) < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S}
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ ζ, L.StepSubSubalgebraEndCond ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBd hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2F.distLeMul (θ := 0) hValuePos_4 (z i)
/-- 由线性关系推出距离的上界。 -/
theorem appStepCond {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (L : LatticeEvaluation M hM) (L' : LatticeEvaluation N hN)
    (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepH (FMS.mapF φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := inlBoundBound L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := inlBoundBound L' pos hν hπ hr' hz' hAevalIffEval
  have cellA := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ (by exact_mod_cast hr₁)
    (fun i => inlBound_4 pos (hz i) hr') (fun i => inlBound_4 pos (hz' i) hr') hζ hζ' s
  have h₁ := (distEq_71 φ hφ _ _).trans_le ((L.distBound_40 s ξ ζ).trans d)
  have h₂ := (L'.distBound_40 s finIdx ζ').trans d'
  have h₃ := dist_triangle4_right (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) (FMS.mapF φ hφ (L.evalEq_14 s ζ)) (L'.evalEq_14 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith
end APF.ResGeo
end
end

/- P.M40626 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open Finset ExpectConst
variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}
/-- 改写后证明UnivFilterH。 -/
theorem cardAux_37 [Nonempty ι] (h : Function.Injective ν) : UnivFilterH ν (1 / Fintype.card ι) := fun c => by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ pos.ne', Nat.cast_le_one]
  exact card_le_one.2 fun i hi j hj => h ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
open Classical in
/-- 按条件分段定义injectiveAux_38。 -/
def injectiveAux_38 [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1
omit [Fintype ι] in
/-- 由injectiveAux_38推出injectiveAux_38非负。 -/
theorem injectiveNonneg [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ injectiveAux_38 ν σ := by
  unfold injectiveAux_38
  split_ifs <;> norm_num
omit [Fintype ι] in
/-- 用反证法证明Function.Injective等条件同时成立。 -/
theorem injectiveNeZero_2 [Zero K] {k : ℕ} {σ : Fin k → ι} (h : injectiveAux_38 ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra hn
  simp only [injectiveAux_38, hn, ite_false, lt_self_iff_false] at h
/-- 分情形证明Fin的上界。 -/
theorem injectiveLePow_2 [Nonempty ι] [Zero K] (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, injectiveAux_38 ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have point : ∀ σ : Fin k → ι, injectiveAux_38 ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    have h₀ : (0 : ℝ) ≤ ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by positivity
    by_cases h : Function.Injective (ν ∘ σ)
    swap
    · simp only [injectiveAux_38, h, false_and, ite_false]
      linarith
    by_cases h' : ∀ v, ν (σ v) ≠ 0
    · simp [injectiveAux_38, h, h']
    obtain ⟨v, hvAux⟩ : ∃ v, ν (σ v) = 0 := by simpa using h'
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    simpa only [injectiveAux_38, h, h', hvAux, and_false, ite_true, ite_false, zero_add] using this
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm, add_mul]
  refine add_le_add (injectiveLePow hν k) ?_
  have := sum_le_card_nsmul univ _ π fun (v : Fin k) _ =>
    (updateEqEq (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (posCardLe_2 hν 0)
  simpa only [card_fin, nsmul_eq_mul] using this
end APF.ResGeo.MatIsSymmCases
end
end

/- P.M22128 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
/-- 汇集t、lam等数据。 -/
structure toAffPt2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
/-- 沿滤子验证toAffPt2。 -/
theorem subIff6 : ∀ᶠ s : Sc in subIff2, toAffPt2 s := by
  filter_upwards [evalEqDep 100, evalE9 100 2, lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
/-- 由线性关系推出s.t为正。 -/
theorem valPos5 : 0 < s.t := by linarith [h.t]
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
/-- 由多项式不等式推出s.lam的上界。 -/
theorem facBd : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
/-- 由线性关系推出s.lam至少为一。 -/
theorem logBd2 : 1 ≤ s.lam := by linarith [h.facBd]
/-- 由线性关系推出s.lam为正。 -/
theorem lamStrictBd : 0 < s.lam := by linarith [h.facBd]
/-- 由pow_pos推出s.inverseLogPower为正。 -/
theorem valPos4 (a : ℕ) : 0 < s.inverseLogPower a := pow_pos (inv_pos.2 h.valPos5) a
/-- 由pow_pos推出s.tiA为正。 -/
theorem valPos21 (c : ℕ) : 0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
/-- 由线性关系推出s.inverseLogPower的上界。 -/
theorem powLeLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.inverseLogPower b ≤ s.inverseLogPower a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
/-- 由inv_pos.2推出s.tiA的上界。 -/
theorem powLeLeOneInvPosLe2 {a b : ℕ} (hab : a ≤ b) : s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
/-- 由Nat.zero_le推出s.tiA至多为一。 -/
theorem oneBd14 (c : ℕ) : s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
/-- 改写后证明乘积为一。 -/
theorem lamEqOne : s.lam * s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
/-- 改写后证明幂恒等式。 -/
theorem pow20 (r a : ℕ) : s.t ^ r * s.inverseLogPower (a + r) = s.inverseLogPower a := by
  rw [Sc.inverseLogPower, Sc.inverseLogPower, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
/-- 改写后证明乘积的上界。 -/
theorem addBd26 (a : ℕ) : 100 * s.inverseLogPower (a + 1) ≤ s.inverseLogPower a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
/-- 由hab推出乘积的上界。 -/
theorem mulBd8 {a b : ℕ} (hab : a < b) : 100 * s.inverseLogPower b ≤ s.inverseLogPower a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
/-- 由h.mulBd8推出乘积至多为一。 -/
theorem mulLeOne2 {a : ℕ} (ha : 0 < a) : 100 * s.inverseLogPower a ≤ 1 := h.mulBd8 ha
/-- 由h.logBd2推出幂的上界。 -/
theorem derivle {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBd2 hab
/-- 逐步推得幂的上界。 -/
theorem lamBd7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivle hab
/-- 由one_le_pow₀推出幂至少为一。 -/
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBd2
/-- 由线性关系推出幂的上界。 -/
theorem lamBd8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
/-- 由多项式不等式推出幂的上界。 -/
theorem lamBd10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBd]
/-- 由le_self_pow₀推出s.J的上界。 -/
theorem powBd52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
/-- 由多项式不等式推出s.J的上界。 -/
theorem powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end toAffPt2
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
/-- 由线性关系推出s.algMap至少为一。 -/
theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
/-- 由epsilon推出所需的f存在。 -/
theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : sm12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcard ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcard ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩
/-- 由h.comp推出Loc。 -/
theorem locAux_13 {q : ℕ} {X : MSS → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
/-- 改写后证明lieLeNorm的上界。 -/
theorem qBd {q : ℕ} [NeZero q] (X : MSS → ZMod q) (ω : MSS) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
/-- 逐点验证moveVar恒等式。 -/
theorem eIdL {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
/-- 逐点验证moveVar恒等式。 -/
theorem zE4 {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
/-- 由iNotMem推出所需的l存在。 -/
theorem mDistinct (q : ℕ) (m : MAI) : ∃ l, m ≠ coordIdx q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)
/-- 用归纳法证明所需的i存在。 -/
theorem existsValuationCond {Y : Type*} {St : ℕ → Y → Prop} {ValH : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValH y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValH y := by
  by_contra none
  have sFinA : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepAux_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFinA M le_rfl
  linarith [hN y]
end APF.ResGeo.L2Pt
end
end
