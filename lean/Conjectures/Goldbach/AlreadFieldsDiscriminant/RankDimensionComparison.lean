import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeWeightedDegrees
import Conjectures.Goldbach.AlreadFieldsDiscriminant.WittCellGeometry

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

/- P.M07047 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 取sm16为MSS → ℤ。 -/
abbrev sm16 := MSS → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 逐点定义castGtNeSec。 -/
def castGtNeSec (Z : σ → sm16) : Measure (σ → ℤ) := prodMes.map fun ω α => Z α ω
/-- 要求Loc等条件同时成立。 -/
def LocMes (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) ≤ π
/-- 要求Loc等条件同时成立。 -/
def SizedCore (X : sm16) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (prodMes.map X) (mes4 x) ≤ π
/-- 要求degMinpoly的上界。 -/
def saMvP (Z Z' : σ → sm16) (π : ℝ) : Prop := eventProb (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
/-- 要求fderivEqAdd的上界。 -/
def MesEquiv (Z : σ → sm16) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (prodMes.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => mesAux6 (Q α : ℤ)) ≤ π
/-- 逐点定义submAux_21。 -/
def submAux_21 (g : sgEquiv) (Z : σ → sm16) : σ → sm16 := fun α => moveVar g (Z α)
/-- 逐点定义sm42。 -/
def sm42 [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (β χ : ℤ) : σ → sm16 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
/-- 要求DependsOn等条件同时成立。 -/
def DependsMes (V : τ → sm16) (w : τ → ℝ) (I' : Finset MAI) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MAI)) ∧ castGtNeSec V = Measure.pi fun β => mes4 (w β)
/-- 要求LocU等条件同时成立。 -/
def ZModCond [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) : Prop :=
  LocU (fun ω α => E α ω) ∧ eventProb (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p
end Arithmetic.E
end
end

/- P.M30928 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
section CMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 验证GaloisConnection。 -/
theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSMS.saEnd) :
    GaloisConnection (Sub.sub34 t : M.Sub ι → M.Sub κ) (Sub.sub53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- 改写后证明秩的上界。 -/
theorem subBound_40 (f : M.toSMS.saEnd) {A F : M.Sub ι} (h : F ≤ Sub.sub18 f ⊥) :
    rank (A.sub3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  rw [sub6 f (A ⊔ F)]
  exact add_le_add (strictrank.monotone ((Sub.galConnectionSub f).monotone_l le_sup_left))
    (strictrank.monotone (le_inf le_sup_right h))
/-- 改写后证明秩恒等式。 -/
theorem subEq_41 (t : Matrix κ ι M.toSMS.saEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.sub34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.sub53 t) := by
  have h := congrArg ENNReal.toReal (M.rel26 t A B)
  rw [rel4, rel4, RLat.rel, RLat.rel, inf_eq_right.2 le_sup_right] at h
  exact h
/-- 逐点验证U.sub3的上界。 -/
theorem singleSubLe (t : Matrix Unit ι M.toSMS.saEnd) (U : M.Sub Unit) (i : ι) :
    U.sub3 (t () i) ≤ (U.pow ι).sub34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.evalSm3.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sum15, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
/-- 由Sub.mul15推出S.oneLeVal恒等式。 -/
theorem subEq_155 (f : S.m.N.toSMS.saEnd) :
    (S.oneLeVal t).sub3 f = Sub.sub3 (f * S.m.a.G.degMinpoly (S.intBd t)) ⊤ := (Sub.mul15 _ _ _).symm
/-- 由线性关系推出基数的上界。 -/
theorem subLeMvPoly {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
      rank (((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))).sub3 (S.m.a.G.degMinpoly (S.intBd (t + a)))) := by
  rw [← Sub.mul15, subEq_155, S.integralBoundEqMvPoly, ← subEq_155]
  have h₁ := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have h₂ := strictrank.monotone (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
/-- 用归纳法证明基数的上界。 -/
theorem cardLeSup (𝒜 : Finset (WCP.ProjH dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    𝒜.card * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WCP.affHt (dep := dep) S.p) with
  | empty => simp [FMS.rank_bot]
  | insert a s hasAux hminAux ih =>
    have kill : (s.sup fun a' => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.sub18 (S.m.a.G.degMinpoly (S.intBd (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galConnectionSub _ _ _).1 <| by
      rw [← Sub.mul15, subEq_155, S.integralBoundEqZero_3 (ne_of_mem_of_not_mem ha' hasAux) (hminAux a' ha'), Sub.botE]
    have h₁ := subBound_40 (A := (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := subLeMvPoly S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hasAux, Nat.cast_succ]
    linarith
/-- 由线性关系推出S.oneLeVal的上界。 -/
theorem mvPolyLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p 1 a < S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) :
    (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.midFldGt {d | ∑ β, S.comapA d β < S.P.N - 2 * Fintype.card (WCP.inrE dep)} := by
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.comapA d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.toCMemIntegralBound.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (oneLeLam S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sum100, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WCP.inrE dep) : ℝ) * 8 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.factorialBoundValuePosLe (Nat.cast_nonneg _)
  have hb0Aux : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  rw [Set.mem_setOf_eq]
  linarith
/-- 由线性关系推出基数的上界。 -/
theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard *
        (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) + rank (S.m.lift (S.X.psIdl S.P)) ≤
      rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) := by
  have fin := pts_2 (oneLeLam S) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
  have cardBd2 : 0 ≤ 4 * Fintype.card (WCP.inrE dep) * S.P.Δ := by have := S.factorialBoundValuePosLe; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35 := fun a ha β => by
    have h₁ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (oneLeLam S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.submAux_35 := (sub_le_self _ cardBd2).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (oneLeLam S β)))
  have lead := cardLeSup S t _ small
  set F := fin.toFinset.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeVal t).pow _).sub34 S.matDep2 := Finset.sup_le fun a ha =>
    singleSubLe S.matDep2 _ ⟨a, (ptsIff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have opTgt := Finset.sup_le fun a ha => mvPolyLeComap S t ht (ptsIff.1 (fin.mem_toFinset.1 ha))
  have mat15 : F ⊓ S.m.lift (S.X.psIdl S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf opTgt S.liftLeCard_2).trans ?_
    rw [← SASupp.inter3, ← S.m.a.G.emptyEqBot]
    exact S.m.a.G.sSubLe fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := rankinf F (S.m.lift (S.X.psIdl S.P))
  have mono := strictrank.monotone (sup_le_sup_right inside (S.m.lift (S.X.psIdl S.P)))
  rw [mat15, FMS.rank_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end

/- P.M69628 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
/-- 改写后证明交恒等式。 -/
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z') :
    S.existsAlgebraicIndepOnInjective t (Z ⊓ Z') = S.existsAlgebraicIndepOnInjective t Z ⊓ S.existsAlgebraicIndepOnInjective t Z' := by
  rw [existsAlgebraicIndepOnInjective, S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h), (ProbabilityMin.galoisConnectionSub_3 S.matDep2).u_inf, inf_inf_distrib_left]
  rfl
/-- 改写后证明基数恒等式。 -/
theorem cardEqPts : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) =
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ProbabilityMin.ptsIff.symm))
/-- 由abs_nonneg推出C₀非负。 -/
private theorem GeneralPositionA.valNonneg3 {S : ResidueParameter dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 由多项式不等式推出秩的上界。 -/
private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 改写后证明S.X.analyticAtA恒等式。 -/
private theorem analyticAtEqSub : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end ResidueParameter
/-- 由多项式不等式推出基数的上界。 -/
theorem disjointUnionA (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WCP.inrE dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.valNonneg3
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 由线性关系推出秩的上界。 -/
private theorem depCondGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.valNonneg3
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top (a := S.X.psIdl S.P))).2
  have bottomCore := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomCore
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkCore : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkCore
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [S.analyticAtEqSub]
/-- 由线性关系推出秩的上界。 -/
theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionA dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basAux⟩ := depCondGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have completionE := basAux S (hS.trans (min_le_right ..)) t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := S.subLeLift (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [ResidueParameter.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [S.analyticAtEqSub]
end APF.PPM.WittGeo
end
end

/- P.M92652 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
/-- 整理多项式得WCP.finsuppWt恒等式。 -/
theorem elimInrE (p : ℕ) (ω : ι → ℝ) (a : WCP.ProjH dep) :
    WCP.finsuppWt p ω a = ∑ β : WCP.inrE dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WCP.finsuppWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明restrictSupport的上界。 -/
theorem mvPolyLeU {K : Type} [Field K] {s : Set (WCP.ProjH dep)} {U : Submodule K (WCP.psIdl K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this
/-- 分情形证明eval3恒等式。 -/
theorem aevalEqEq_32 (T : Finset ι) (β : WCP.inrE dep) : (eval3 (evalEqZero3 dep T) β : ℝ) = WCP.valLtOne2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, WCP.valLtOne2, h]
variable (S : ResidueParameter dep)
/-- 由S.oneLeVal构造finrankBound_4。 -/
def finrankBound_4 (t : WCP.inrE dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep) := {
  carrier := {φ | (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ L}, add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.addBd11 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.botE]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.smulMemLe _ _ _).trans hφ }
/-- 由Nat.cast_pos.2推出S.p的上界。 -/
theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
/-- 由one_le_pow₀推出幂的上界。 -/
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 由castPosOutLt推出S.comapA非负。 -/
theorem comapNonneg_2 (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : 0 ≤ S.comapA d β := by
  have := castPosOutLt S
  unfold ResidueParameter.comapA WittGeo.comapA
  positivity
/-- 化简后证明和式恒等式。 -/
theorem comapEq_17 (d w : WCP.inrE dep → ℕ) (β : WCP.inrE dep) :
    S.comapA (d + w) β = S.comapA d β + w β / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
  simp only [ResidueParameter.comapA, WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_75 : Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.cardDepLe
  have := S.ok.ε_pos
  have := S.valPos7
  rw [S.ok.variableChangeEq]
  nlinarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 由线性关系推出幂的上界。 -/
theorem powLeComap (h : S.GeneralPositionA t C₀) {s : WCP.ProjH dep} {d : WCP.inrE dep → ℕ} (hd : d ∈ S.intBd (t + s)) (β : WCP.inrE dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.toCMemIntegralBound.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]
/-- 由线性关系推出WCP.smDep9的上界。 -/
theorem submDepLeFinrankBound (h : S.GeneralPositionA t C₀) : WCP.smDep9 S.p dep (midCl S.p) 1 S.P.N ≤ finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
  refine mvPolyLeU fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  rw [← hs, elimInrE] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  rw [Set.mem_setOf_eq]
  linarith
/-- 逐点验证S.oneLeVal的上界。 -/
theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexA S.p dep S.P.N → midCl S.p}
    (hvAux : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeVal t).colImage v ≤ S.existsAlgebraicIndepOnInjective t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.scalarImIff.1 hx
  refine ⟨Sub.evalSm3.2 fun a => (S.oneLeVal t).1.smul_mem (v a) hg, hvAux ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sum15, ResidueParameter.matDep2]
/-- 改写后证明S.m.lift的上界。 -/
theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.psIdl S.P) := by
  rw [← S.m.hLiftEq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.diffEventuallySubsetLe _)
/-- 由线性关系推出U.sub3的上界。 -/
theorem logLeMax {f : S.m.N.toSMS.saEnd} (hf : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2)) (U : S.m.N.Sub Unit) :
    U.sub3 f ≤ S.m.lift (S.X.psIdl S.P) := by
  refine (Sub.monotoneLLe f (le_top.trans S.m.a.G.univEqTop.ge)).trans ((S.depSubm_2 hf _).trans ?_)
  refine le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.comapA d β := Finset.sum_nonneg fun β _ => comapNonneg_2 S d β
  rw [Set.mem_setOf_eq]
  simp only [comapEq_17, Finset.sum_add_distrib]
  linarith [cardBound_75 S, S.cut, S.ok.hMulBound_2, S.factorialBoundValuePosLe, S.valPos7]
/-- 由线性关系推出乘积的上界。 -/
theorem sizeBound_10 (h : S.GeneralPositionA t C₀) (z : WCP.inrE dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤ θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3
        (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T (WCP.wittVec2 S.p (midCl S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubm_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [comapEq_17 S d w β, (powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, elimInrE] at ha
  simp only [← aevalEqEq_32, evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
/-- 改写后证明基数的上界。 -/
theorem submDepLeFinrankBound_3 (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T) (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map
      (LinearMap.mulLeft (midCl S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subAux_73 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := S.h.lift.point z
  have main := (sizeBound_10 h (fun β => z β.1.1) T ha hJA).trans (liftBound_6 _)
  have small := (logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.subAux_73 z T θ))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
/-- 由线性关系推出WCP.smDep9的上界。 -/
theorem submDepLeFinrankBound_2 (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WCP.smDep9 S.p dep (midCl S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subAux_74 ω γ)) := by
  refine mvPolyLeU fun a (ha : γ ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.coordLeZero ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.liftBound_2 d).trans (le_trans (S.m.mono ?_) (liftBound_6 _))
  have measGt : MeasurableSet {x : srA (WCP.inrE dep) | ∀ β, |S.P.y x β - S.comapA d β| ≤ 2} := by
    have := S.P.msSr (B := WCP.inrE dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.one7]
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) (msSetBd2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, opTgt⟩
  rw [← hs, elimInrE] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.comapA d β := (abs_le.1 (opTgt β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(powLeComap h hd β).1, S.factorialBoundValuePosLe]) (ω _).2
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M89801 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CRL L] {C : MsSpaceCell Ω L} {g : L ≃o L}
end Fixed
section mEAux
variable {B : Type} [Fintype B] [DecidableEq B]
omit [DecidableEq B] in
/-- 化简后证明degNeEval恒等式。 -/
theorem sumEq_406 (t : B → ℝ≥0) (ω : srA B) : degNeEval 0 t ω = ∑ β, t β * (ω β).2 := by simp [degNeEval]
variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD)
/-- 改写后证明所需的g存在。 -/
theorem zModE3 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.psIdl P) = X.psIdl P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArHeights2 X.C g {ω | c ≤ degNeEval s t ω} := fun s t c h =>
    ⟨msSetBd2 s t c, by rw [← X.one7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArHeights2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ArHeights2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [single52] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ArHeights2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sumEq_406] using level 0 1 P.N zero_le
  have M : ArHeights2 X.C g P.sr28 := by
    rw [BindD.sr28, Set.ofPred_forall]
    exact .memInter fun β => (v β P.A).eval24 (x β)
  have out : ArHeights2 X.C g {ω | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .indicatorA2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.eval24 (out.mvPNeEval2 sum)).2⟩
/-- 改写后证明秩恒等式。 -/
theorem realEq_14 (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  have inter := P.msSetSr.inter (msSetBd2 s t c)
  rw [← cellEqFIff X (inter.union P.msSetSr3), X.C.hCell2 _ _ inter P.msSetSr3,
    X.C.hCellE _ _ P.msSetSr (msSetBd2 s t c), X.one7]
  rfl
/-- 改写后证明秩恒等式。 -/
theorem realEq_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  obtain ⟨g, len, hg, hM, hO⟩ := zModE3 X P z
  rw [← realEq_14 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P), g.map_sup, g.map_inf, hg, hM, hO]
omit [DecidableEq B] in
/-- 由not_le.1推出属于P.sr49。 -/
theorem subringStrictBound_2 {ω : srA B} (h : ω ∈ P.sr28) (h' : ω ∉ P.sr50) :
    ω ∈ P.sr49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩
/-- 分情形证明基数的上界。 -/
theorem aevalEqLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (eval3 T) 0 (T.card * P.A - θ) ⊔ X.psIdl P) - rank (X.psIdl P) ≤
      (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalCond (fun β => eval3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realEq_7, MatZeroLocus.psIdl, cellEqFIff X P.msSetSr3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.sr50
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := subringStrictBound_2 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sum175, evalIdEqSum] at hω
  have powNeZero := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [morGt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at powNeZero
  rw [evalIdEqSum]
  linarith
/-- 由线性关系推出秩的上界。 -/
theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) : rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.psIdl P) - rank (X.psIdl P) ≤
    X.analyticAtA P - (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N)) := by
  have le : X.psIdl P ≤ X.M P :=
    X.C.cellBd P.msSetSr3 P.msSetSr (Filter.Eventually.of_forall fun _ hx => hx.1)
  have disjointSpan : Disjoint (P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50) (P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, sumEq_406] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50 ∪ P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N) ⊆ P.sr28 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := exCastSubmat j κ) sub
  rw [measureReal_union disjointSpan (P.measurableSetSubring_6 (measurableSetAux_3 _ _ _))] at add
  rw [realEq_7, MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 le, subCardEq, subCardEq, MatZeroLocus.M, cellEqFIff X P.msSetSr]
  linarith
end mEAux
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M19465 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 由S.P.r构造zMod7。 -/
def zMod7 (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalCond τ c N')
/-- 逐点定义logLeRk。 -/
def logLeRk (τ : WCP.inrE dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
/-- 要求两项条件等条件同时成立。 -/
def sm3 (τ : WCP.inrE dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β
/-- 由线性关系推出基数至多为一。 -/
theorem cardLeOne_5 : 100 * (Fintype.card (WCP.inrE dep) * S.P.ε) ≤ 1 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 由线性关系推出S.P.ε至多为一。 -/
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 由mul_nonneg推出zMod7非负。 -/
theorem zModNonneg (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : 0 ≤ zMod7 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
/-- 由volumeBound推出zMod7的上界。 -/
theorem zModBound_5 (τ : WCP.inrE dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : zMod7 S τ c N₁ ≤ zMod7 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
/-- 由多项式不等式推出系数的上界。 -/
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have pos : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := zModNonneg S 0 0 _
  have opTgt := (abs_le.1 S.analyticAtLeCard).1
  nlinarith [cardLeOne_5 S]
/-- 化简后证明zMod7的上界。 -/
theorem zModBd (τ : WCP.inrE dep → ℝ) (c : ℝ) : zMod7 S τ c S.P.N ≤ 2 * S.X.analyticAtA S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _)) S.ok.r_pos.le) (volumeLeAnalyticAt_2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩
/-- 由线性关系推出差的上界。 -/
theorem depLeCard (τ : WCP.inrE dep → ℝ) (c : ℝ) : |(exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalCond τ c S.P.N)) - zMod7 S τ c S.P.N| ≤
    20 * Fintype.card (WCP.inrE dep) * S.P.ε * S.X.analyticAtA S.P := by
  have flat := S.ok.hMulBound_9 _ (measurableSetAux_3 τ c S.P.N) fun x hx β =>
    ⟨(singleLeSumMemUnivMem τ c _ x hx β).1, by linarith [(singleLeSumMemUnivMem τ c _ x hx β).2, S.valPos7]⟩
  have pos : 0 ≤ 10 * Fintype.card (WCP.inrE dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (zModBd S τ c) pos).trans_eq (by ring))
/-- 由线性关系推出所需的C存在。 -/
theorem submLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ResidueParameter dep) (τ : WCP.inrE dep → ℝ) (c : ℝ), sm3 τ →
    zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
      zMod7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  refine ⟨8 * Fintype.card (WCP.inrE dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7 (by positivity)
    (by linarith [cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S)
    (show 0 ≤ C * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  unfold zMod7
  linarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 借助单调性证明秩的上界。 -/
theorem mulBoundAux_122 (h : S.GeneralPositionA t C₀) : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)
/-- 由线性关系推出zMod7的上界。 -/
theorem zModLeAnalyticAt (h : S.GeneralPositionA t C₀) {τ : WCP.inrE dep → ℝ} (hτ : sm3 τ) (c : ℝ) :
    zMod7 S τ c S.P.N ≤ logLeRk S τ c * rank (S.oneLeVal t) + 2 * |C₀| * S.P.ε * S.X.analyticAtA S.P := by
  have count := mul_le_mul_of_nonneg_right (volumeLePts (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) (fun β => (hτ.1 β).1) c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).1
    (measureReal_nonneg (μ := volume) (s := CoeffEvalCond τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (zModBd S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold zMod7 logLeRk ResidueParameter.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
/-- 由线性关系推出所需的C存在。 -/
theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ResidueParameter dep) t, S.GeneralPositionA t C₀ →
    ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), sm3 τ → c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
      logLeRk S τ c * rank (S.oneLeVal t) ≤ zMod7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, cardBd2⟩ := submLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalCond τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans (cardBd2 S τ c' hτ)
  have small : C * S.P.ε * S.X.analyticAtA S.P ≤ C * 1 * S.X.analyticAtA S.P := by gcongr; exact oneBound_44 S
  have bound : zMod7 S τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + C) * S.X.analyticAtA S.P := by
    linarith [zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold zMod7 logLeRk ResidueParameter.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
variable (S)
/-- 化简后证明属于pts。 -/
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WCP.ProjH dep) :
    a ∈ pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WCP.finsuppWt S.p 1 a < S.P.N ∧ WCP.finsuppWt S.p ω a ≤ c := by
  have := castPosOutLt S
  simp only [elimInrE, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity
/-- 改写后证明秩恒等式。 -/
theorem finrankEq_7 (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [ResidueParameter.subDep, singleEqRk, LinearEquiv.finrank_map_eq]
/-- 由2推出S.subDep的上界。 -/
theorem leRflSubmLe (t : WCP.inrE dep → ℕ) {b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvAux)
/-- 改写后证明S.submDep_11的上界。 -/
theorem distSubmLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submDep_11 z T θ ≤ S.submDep_11 z T θ' := by
  rw [ResidueParameter.submDep_11, ResidueParameter.submDep_11, ← S.h.dist.real21 _ S.cutValuePosLe, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))
/-- 用外延性验证维数恒等式。 -/
theorem finrankEqAevalEq (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (S.submDep_11 z T θ) : ℝ) = logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [ResidueParameter.submDep_11, WCP.finrankEqDep, logLeRk]
  simp only [aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ)) (Set.ext fun a => (ptsIff S _ θ a).symm)
/-- 改写后证明基数的上界。 -/
theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) ≤
    Module.finrank (midCl S.p) (S.submDep_12 ω γ) + logLeRk S (fun β => ω β.1.1) γ := by
  have fin := pts_2 (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) fun β => oneLeLam S _
  have total := ptsIff S 0 0
  rw [S.cardEqPts, ResidueParameter.submDep_12, WCP.finrankEqDep_3, logLeRk, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (ptsIff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [elimInrE]⟩
/-- 分情形证明sm3。 -/
theorem submGtAevalEq {T : Finset ι} (h : (evalEqZero3 dep T).Nonempty) : sm3 fun β => (eval3 (evalEqZero3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [eval3, hβ]⟩
  by_cases h : β ∈ evalEqZero3 dep T <;> simp [eval3, h]
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M38633 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 由le_sup_right推出S.X.psIdl的上界。 -/
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.psIdl S.P ≤ S.subAux_73 z T θ ∧ S.subAux_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 由le_sup_right推出S.X.psIdl的上界。 -/
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.psIdl S.P ≤ S.subAux_74 ω γ ∧ S.subAux_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 改写后证明S.oneLeVal的上界。 -/
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionA t C₀) (φ : WCP.psIdl (midCl S.p) dep) {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z)
    (hφ : (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeVal t).colImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq_proof_type : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.xEqY_25]
    exact S.h.bas.sum_equivFun _
  have signE : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
    refine ProbabilityMono.submDepLeFinrankBound h ((S.h.dist.ker _ S.cutValuePosLe).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq_proof_type, sub_self]
  have hMvPEqLeTrans : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift Z) := le_trans signE (S.m.mono hZImpl)
  exact ProbabilityMono.scalarColumnImageBound_7 (((ProbabilityMono.finrankBound_4 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hMvPEqLeTrans)
/-- 由定义得S.subDep的上界。 -/
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionA t C₀) {U : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z) (hU : U ≤ ProbabilityMono.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
/-- 改写后证明基数的上界。 -/
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submDep_11 z T (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)) ≤ S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ) := by
  rw [submDep_11, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityMono.submDepLeFinrankBound_3 h z T θ)
/-- 改写后证明S.subDep的上界。 -/
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subDep t (S.submDep_12 ω γ) ≤ S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ) := by
  rw [submDep_12, ← S.h.dist.signE _ S.cutValuePosLe _ fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityMono.submDepLeFinrankBound_2 h ω γ)
/-- 由线性关系推出秩的上界。 -/
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : rank (S.subAux_73 z T θ) - rank (S.X.psIdl S.P) ≤ (exCastSubmat (fIff dep) S.κ).real
    (S.P.subringAux_55 (CoeffEvalCond (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) :=
  ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
/-- 由subLeAnalyticAt推出秩的上界。 -/
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subAux_74 ω γ) - rank (S.X.psIdl S.P) ≤
    S.X.analyticAtA S.P - (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalCond (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityMono.subLeAnalyticAt S.X S.P _ γ
end ResidueParameter
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBd2⟩ := ProbabilityMono.submLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := ProbabilityMono.submGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmLe S t (ProbabilityMono.distSubmLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ')) (S.subDep t (S.submDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (cardBd2 S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := disjointUnionA dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mulReal => ?_⟩
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S (hε.trans (min_le_left _ _)) t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  linarith
end APF.PPM.WittGeo
end
end

/- P.M25942 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
/-- 由线性关系推出交的上界。 -/
private theorem monoInfLeLe {L : Type*} [CRL L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RLat.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RLat.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RLat.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CRL.padicNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RLat.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith
section measurabilityAux
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 改写后证明秩恒等式。 -/
private theorem polynomialEq_46 {g : M.toSMS.saEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) : rank (A.sub3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  have isRelBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := isRelBind.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.sub18 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aId4 _).ge.trans ?_)
    rw [← one]
    refine (Sub.addBd11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mul15] <;>
      refine (Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le ?_)).trans (Sub.subEqBot5 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [sub6 (Polynomial.aeval g f) A, bot, FMS.rank_bot, add_zero]
/-- 改写后证明求值的上界。 -/
private theorem polynomialLeB {g : M.toSMS.saEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.sub3 (g ^ i) ≤ B) : A.sub3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mul15]
    exact ((Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le hA)).trans (Sub.subEqBot5 _).le).trans bot_le
end measurabilityAux
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 由ceil_lt_add_one推出S.submAux_35的上界。 -/
private theorem submLtAdd : (S.submAux_35 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.valPos7.le
/-- 由多项式不等式推出S.P.N的上界。 -/
private theorem posCardLe : 8 ≤ S.P.N := by
  have h₁ := S.factorialBoundValuePosLe
  have h₂ := S.ok.cardDepLe
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := by positivity
  rw [S.ok.variableChangeEq] at h₁
  nlinarith [S.valPos7]
/-- 由S.P.msSr推出MeasurableSet。 -/
private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.srCl ∩ {ω | ∀ β' : WCP.inrE dep, S.P.y ω β' ≤ c}) := by
  have := S.P.msSr (B := WCP.inrE dep)
  refine S.P.msSetSr2.inter ?_
  measurability
/-- 由线性关系推出S.P.y非负。 -/
private theorem valueNonneg_185 {ω : srA (WCP.inrE dep)} (h : ω ∈ S.P.srCl) (β : WCP.inrE dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [morGt] at h₁
  exact ⟨(h.2 β).1, by simp only [BindD.y]; linarith⟩
/-- 由多项式不等式推出乘积的上界。 -/
private theorem fIffLeCard : (exCastSubmat (fIff dep) S.κ).real (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep)) := by
  have hN := S.posCardLe
  have hNBd4 := S.submLtAdd
  let G : Set (WCP.inrE dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2} ⊆ S.P.subringAux_55 G := fun ω h =>
    ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => by linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩
  have intE : volume.real G = (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hMulBound_9 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [intE] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]
/-- 由多项式不等式推出秩的上界。 -/
private theorem cellLeCard (β : WCP.inrE dep) :
    rank (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submAux_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [BindD.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.valueNonneg_185 h.1 β
    have completionE := S.ok.completionE β
    simp only [BindD.y] at h₁
    have hj : (0 : ℝ) < (fIff dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (fIff dep β * (ω β).1 + (ω β).2) / (fIff dep β + 1) + (S.P.A + S.P.Δ) / (fIff dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fIff dep β)) (h₀.trans h₁.le)]
    linarith [S.submLtAdd, S.valPos7]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.fIffLeCard (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]
/-- 用反证法证明秩的上界。 -/
theorem liftLeCard (β : WCP.inrE dep) :
    rank (S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have meet := S.cellLeCard β
  set E := S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35) with hY
  let T : Set (srA (WCP.inrE dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.msSetSr4 (B := WCP.inrE dep)
  have hK : S.X.smMat5 S.P ≤ S.X.C.cell S.P.sr49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCell2 _ _ hV.compl hT]
    refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.sr49 ⊔ Y ⊓ S.X.C.cell S.P.sr49ᶜ :=
    S.X.single26 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have logA : rank (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P)) ≤ rank (E ⊓ Y) + val (S.X.C.cell T) :=
    monoInfLeLe (S.X.C.isComplCell hV) keep
      (S.X.C.cellBd (S.measurableSetBound_6 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.hCellEqReal T hT, S.X.law] at logA
  rw [← S.m.hLiftEq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [powSucc (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    valNonneg5 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.smMat5 S.P)]
/-- 改写后证明幂恒等式。 -/
private theorem mulEqEqMvPoly (β : WCP.inrE dep) (i : ℕ) :
    S.mulEq β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [mulEq, ← pow_mul, map_pow]
/-- 清分母后证明幂的上界。 -/
private theorem mulEqBound (β : WCP.inrE dep) (i : ℕ) {H H' : Set (WCP.inrE dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapA d' β = S.comapA d β + i → (∀ β' ≠ β, S.comapA d' β' = S.comapA d β') → d' ∈ H') :
    (S.m.a.G.midFldGt H).sub3 (S.mulEq β ^ i) ≤ S.m.a.G.midFldGt H' := by
  have mv := S.mvPolyMonomial_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mulEqEqMvPoly] at mv
  refine (S.m.a.G.sBdSubIdLe (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sSubLe ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [WittGeo.comapA, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [WittGeo.comapA, Finsupp.single_eq_of_ne hβ]
/-- 由线性关系推出乘积的上界。 -/
private theorem comapLeLift : S.m.a.G.midFldGt {d | ∀ β', S.comapA d β' ≤ 2 * S.submAux_35} ≤
    S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2})) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBd ?_ (S.measurableSetBound_6 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.msSr (B := WCP.inrE dep)
    refine S.P.msSetSr2.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']
/-- 逐点验证幂的上界。 -/
private theorem depComap (β : WCP.inrE dep) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddA + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submAux_35}).sub3
      (idealSpan S.m.a.T (WCP.wittVec2 S.p (midCl S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35)) := by
  have evalEqCard : eval3 {β} = Pi.single β 1 := by
    funext β'
    simp [eval3, Pi.single_apply]
  rw [Sub.mul15, ← evalEqCard]
  refine (Sub.monotoneLLe _ (S.depSubm_2 hJA _)).trans (S.m.a.G.sBd3 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddA + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.comapA (d + w) β = S.comapA d β + (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
    simp only [WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.comapA d β ≤ S.submAux_35 from hd]
/-- 由线性关系推出秩的上界。 -/
theorem subLeCard_4 (β : WCP.inrE dep) :
    rank (Sub.sub18 (S.mulEq β ^ S.submAux_35) ⊥ ⊓ S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submAux_35 ∧ ∀ β', S.comapA d β' ≤ 2 * S.submAux_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  obtain ⟨J, hJA, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.mulEq β) f := e
  rw [← polynomialEq_46 hf inf_le_left]
  refine (powSucc (le_inf ?_ ?_)).trans (S.liftLeCard β)
  · refine (polynomialLeB f inf_le_left fun i hi => ?_).trans S.comapLeLift
    refine (Sub.monotoneLLe _ inf_le_right).trans (S.mulEqBound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    refine (Sub.monotoneLLe _ (inf_le_right.trans (S.m.a.G.sSubLe ?_))).trans (S.depComap β hJA)
    exact fun d hd _ => hd.1
/-- 用归纳法证明乘积的上界。 -/
private theorem subLeCard_5 (T : Finset (WCP.inrE dep)) :
    rank (Sub.sub18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submAux_35))) ⊥ ⊓
      S.m.a.G.midFldGt {d | (∀ β ∈ T, S.comapA d β ≤ S.submAux_35) ∧ ∀ β, S.comapA d β ≤ 2 * S.submAux_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.sub18 (1 : S.m.N.toSMS.saEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aId4 _).ge.trans ((Sub.galConnectionSub _).l_u_le _))
    simp [bot, FMS.rank_bot]
  | insert β T hβ ih =>
    rw [sub6 (S.mulEq β ^ S.submAux_35), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mulEqEqMvPoly]
    refine add_le_add ((powSucc (le_inf ?_ ?_)).trans ih) ((powSucc (le_inf inf_le_right ?_)).trans (S.subLeCard_4 β))
    · refine (Sub.galConnectionSub _).le_u ?_
      rw [← Sub.mul15]
      exact (Sub.galConnectionSub _).l_le inf_le_left
    · refine (Sub.monotoneLLe _ inf_le_right).trans
        (S.mulEqBound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))
/-- 由线性关系推出基数的上界。 -/
theorem kernel : rank (S.cardEqLinMap ⊓ S.m.a.G.midFldGt {d | ∀ β, S.comapA d β ≤ S.submAux_35}) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe fun d hd _ => ?_)))
    ((S.subLeCard_5 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.submAux_35]⟩
  · rw [Finset.card_univ]
    ring
end ResidueParameter
end APF.PPM.WittGeo
end
end

/- P.M43370 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIcc
open FMS SMS
section Cube
variable {B : Type} [Fintype B]
/-- 逐点定义expE。 -/
def expE (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y
omit [Fintype B] in
/-- 化简后证明属于expE。 -/
theorem subIff14 {x y : ℝ} {v : B → ℝ} : v ∈ expE B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [expE, Set.mem_univ_pi, Set.mem_Icc]
/-- 由univ_pi推出MeasurableSet。 -/
theorem measurableSetExpEq (x y : ℝ) : MeasurableSet (expE B x y) := .univ_pi fun _ => measurableSet_Icc
/-- 改写后证明volume.real恒等式。 -/
theorem volumeEqCard_2 {x y : ℝ} (h : x ≤ y) : volume.real (expE B x y) = (y - x) ^ Fintype.card B := by
  rw [expE, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 取cellA为(S.p : ℝ) ^ β.1.2。 -/
abbrev cellA (β : WCP.inrE dep) : ℝ := (S.p : ℝ) ^ β.1.2
/-- 由one_le_pow₀推出cellA至少为一。 -/
theorem oneBound_81 (β : WCP.inrE dep) : 1 ≤ cellA S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 由线性关系推出基数至多为一。 -/
theorem cardLeOne : 100 * Fintype.card (WCP.inrE dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.cardDepLe]
/-- 由mul_nonneg推出基数非负。 -/
theorem cardNonneg : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
/-- 由线性关系推出S.P.ε的上界。 -/
theorem cardDepLe : S.P.ε ≤ 1 / 100 := by linarith [cardLeOne S, cardNonneg S]
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_65 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (cardDepLe S) S.valPos7.le
  linarith [S.ok.variableChangeEq]
/-- 改写后证明商的上界。 -/
theorem comapBound_5 {t d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (β : WCP.inrE dep) :
    t β / cellA S β ≤ S.comapA d β ∧ S.comapA d β < t β / cellA S β + 1 := by
  obtain ⟨low, high⟩ := S.toCMemIntegralBound.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (oneBound_81 S β))).2 (oneBound_81 S β))
/-- 由framePre构造elimInrDep_7。 -/
def elimInrDep_7 (a : ℝ) : Set (WCP.inrE dep → ℕ) := ⋃ t ∈ framePre (cellA S) a S.P.Δ, S.intBd t
variable {S} {a : ℝ}
/-- 化简后证明属于elimInrDep_7。 -/
theorem powIff_35 {d : WCP.inrE dep → ℕ} : d ∈ elimInrDep_7 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.ddA = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩
/-- 由线性关系推出和式的上界。 -/
theorem aLeComap {d : WCP.inrE dep → ℕ} (h : d ∈ elimInrDep_7 S a) (β : WCP.inrE dep) :
    a ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ + 1 := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have opTgt := comapBound_5 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]
/-- 由线性关系推出属于elimInrDep_7。 -/
theorem dMembership {d : WCP.inrE dep → ℕ} (h : ∀ β, a + 1 ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ) :
    d ∈ elimInrDep_7 S a := by
  have own : d ∈ S.intBd fun β => d β / S.p ^ S.ddA := fun _ => rfl
  refine powIff_35.2 fun β => ⟨_, rfl, ?_⟩
  have opTgt := comapBound_5 S own β
  constructor <;> linarith [(h β).1, (h β).2]
/-- 逐点验证秩恒等式。 -/
theorem framePreEq_4 {Z : S.m.N.Sub Unit} (h : S.m.a.G.IsLocalIdeal Z) :
    rank (Z ⊓ S.m.a.G.midFldGt (elimInrDep_7 S a)) = ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (Z ⊓ S.oneLeVal t) :=
  h.sum93 _ _ fun _ _ _ _ hNeA => Set.disjoint_left.2 fun _ hd hd' =>
    hNeA (funext fun β => (hd β).symm.trans (hd' β))
/-- 改写后证明秩恒等式。 -/
theorem cellEqFIff {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) :
    rank (S.X.C.cell E) = (exCastSubmat (fIff dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.hCellEqReal E hE, subCardEq]
/-- 由线性关系推出S.m.a.G.midFldGt的上界。 -/
theorem liftBound_13 : S.m.a.G.midFldGt (elimInrDep_7 S a) ≤
    S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  refine S.X.C.cellBd (S.P.msSetSr2.inter ?_) (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, subIff14.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs measurable_const
  · have opTgt := abs_le.1 (hω.2 β)
    have hDep_3 := aLeComap hd β
    constructor <;> linarith
/-- 由线性关系推出和式的上界。 -/
theorem liftBound_11 : S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.midFldGt (elimInrDep_7 S a) := by
  refine (S.m.liftLeComap _ (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine dMembership fun β => ?_
  have opTgt := abs_le.1 (hd β)
  have hSubIffEq_2 := subIff14.1 hω.1.2 β
  constructor <;> linarith
/-- 由线性关系推出和式的包含关系。 -/
theorem subringInclusion_3 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.subringAux_124 (expE (WCP.inrE dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.srCl := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have hSubIffEq_2 := subIff14.1 hω.2 β
  simp only [BindD.y, morGt] at level hSubIffEq_2
  constructor <;> linarith [S.factorialBoundValuePosLe, S.ok.hMulBound_2, S.valPos7]
/-- 由matMass推出exCastSubmat的上界。 -/
theorem depLeLift {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.srCl) :
    (exCastSubmat (fIff dep) S.κ).real E ≤ rank (S.m.lift (S.X.C.cell E)) := by
  have matMass : E ∩ S.P.sr28 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have hAlgClosId3 : E ∩ (S.P.sr28 \ S.P.srCl) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.hLiftBound (S.X.C.cell E)
  rwa [MatZeroLocus.M, MatZeroLocus.smMat5, ← S.X.C.hCellE _ _ hE S.P.msSetSr,
    ← S.X.C.hCellE _ _ hE (S.P.msSetSr.diff S.P.msSetSr2), matMass, hAlgClosId3, S.X.C.cellEqBot, FMS.rank_bot,
    sub_zero, cellEqFIff hE] at this
/-- 由线性关系推出秩的上界。 -/
theorem liftLeDep {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) : rank (S.m.lift (S.X.C.cell E)) ≤
    (exCastSubmat (fIff dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have h₁ := S.m.logLePow (S.X.C.cell E)
  have h₂ : rank (S.X.C.cell E ⊓ S.X.M S.P) ≤ rank (S.X.C.cell E) := powSucc inf_le_left
  linarith [valNonneg5 (S.X.C.cell E ⊓ S.X.smMat5 S.P), cellEqFIff (S := S) hE]
/-- 由多项式不等式推出秩的上界。 -/
theorem cardBound_60 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) ≤
    (1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a - 2) (a + S.P.Δ + 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WCP.inrE dep) ≤ _ :=
    powBoundAux_126 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.facBd]) (by linarith)
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (powSucc (liftBound_13 (a := a))).trans (liftLeDep (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_67 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤
      rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a + 3) (a + S.P.Δ - 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WCP.inrE dep) :=
    powBoundAux_143 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.facBd])
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (depLeLift (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)) (subringInclusion_3 ha ha')).trans
    (powSucc liftBound_11)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 - Fintype.card (WCP.inrE dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
end APF.PPM.WittGeo.RPosPiUnivIcc
end
end

/- P.M58451 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由线性关系推出基数的上界。 -/
theorem ResidueParameter.expLeRange (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ) {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal (t + a)) := by
  have rank := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have image := powSucc ((S.mvPolyMonomial_2 a).oneLeVal t)
  have kernel := powSucc (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
namespace RPosPiUnivIcc
variable (S : ResidueParameter dep)
/-- 由线性关系推出基数的上界。 -/
private theorem subBound_42 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
/-- 化简后证明属于framePre。 -/
private theorem framePreEq_11 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
/-- 由线性关系推出属于framePre。 -/
private theorem framePreLeCard : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _]
/-- 由线性关系推出基数的上界。 -/
private theorem rkLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
/-- 由线性关系推出基数的上界。 -/
private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
/-- 清分母后证明所需的t存在。 -/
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
end RPosPiUnivIcc
/-- 由线性关系推出所需的t存在。 -/
theorem appE2 (dep : ι → ℕ) : DepCond_6 dep fun S C => ∃ t, S.GeneralPositionA t C := by
  refine ⟨5 * (13 * Fintype.card (WCP.inrE dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := RPosPiUnivIcc.subLeMul_8 S rfl
  rw [RPosPiUnivIcc.frameIffMul (RPosPiUnivIcc.oneBound_81 S)] at ht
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
