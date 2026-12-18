import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.LocalRankDefects
import Conjectures.Goldbach.AlreadRidoutPlaces.SlopeMaximizers

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 从子模族的闭性出发，比较有限质量系统的滤过与交叠。 -/

/- P.M99878 → P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
   直接导入 P.M44585、P.M68411、P.M06609、P.M72803。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 以逐层的超模不等式控制两个积分次数之和。 原名 w357961.w560912.w927244。-/
theorem integratedSupermodular (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2F L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDeg deg x + integratedDeg deg y ≤ integratedDeg deg (RMA.box x y) := by
  rw [distIffEq]
  exact degBd2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
end L2F
end APF
end
end

/- P.M81167 → P.Framework.SubmoduleSystems.CAT0Geometry.MaxBound
   直接导入 P.M03773、P.M64211。-/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L : Type*} [CRL L]
/-- 用截面与格元的交并运算比较锥上的配对。 原名 w357961.w560912.w047084.w881159。-/
private theorem pairingMaxAtStep (x : L2F L) (S : L) : cPair (ofLatEl S) x ≤ cPair (ofLatEl (x.step 0)) x ∧
    (cPair (ofLatEl (x.step 0)) x ≤ cPair (ofLatEl S) x → S ≤ x.step 0) := by
  have int := fun U => intgGtStep U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (strictMonotoneLe inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (strictMonotoneLe inf_le_right) _
  simp only [stepE3]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := fEqVolume (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (RLat.aLeB (by rw [RLat.rel]; linarith)).trans (x.anti hbc.le)
/-- 从配对减去秩的倍数，比较任意格元与截面。 原名 w357961.w560912.w047084.w383440。-/
theorem pairingAfterRankPenalty (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := by
  simpa only [matE26, matIdEq, natAbsEqStep, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    pairingMaxAtStep (x.shift (-a)) S
end APF.L2F.InfEqLeftStep
end
end

/- P.M17602 → P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
   直接导入 P.M71103、P.M19375、P.M97898、P.M39259。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 平移滤过并利用互补关系，控制扣除秩项后的配对。 原名 w357961.w560912.w383440。-/
theorem pairingAfterRankPenalty (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := InfEqLeftStep.pairingAfterRankPenalty x a S
section Shift
variable {n n' x y z : L2F L} (h : IsOpp n n')
include h
end Shift
section shiftInProof_8
variable {L' : Type*} [CRL L'] (f : L →o L') (hvAux : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
end shiftInProof_8
end L2F
end APF
end
end

/- P.M00188 → P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
   直接导入 P.M65838。-/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L : Type*} [CRL L]
/-- 比较向下离散化后的截面与原截面。 原名 w357961.w560912.w299680。-/
theorem roundedStepLe (x : L2F L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _
/-- 离散化至步长 δ 后，截面的范围最多扩大一个步长。 原名 w357961.w560912.v804745.v189190。-/
theorem LowS.roundedSupport {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) : LowS (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((roundedStepLe x hδ a).trans (h.high a (by linarith)).le)
/-- 有界步长滤过离散化后只取有限多个值。 原名 w357961.w560912.v804745.w375817。-/
theorem LowS.finiteRoundedRange {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := rangeInlBd x 0 hδ (R + δ).toNNReal
  rwa [((h.roundedSupport hδ).mono (Real.le_coe_toNNReal _)).lamE2] at this
end L2F
end APF
end
end

/- P.M36691 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
   直接导入 P.M95519。-/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L]
/-- 逐点比较次数函数，再对滤过积分。 原名 w357961.w925553.w416546。-/
theorem monotoneDegree {f g : L → ℝ} (pairIdentity : f ⊥ = 0) (g0Impl : g ⊥ = 0) {x : L2F L} (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a)) (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    integratedDeg f x ≤ integratedDeg g x := by
  rw [deg2 (intgGtStep10 pairIdentity hx), deg2 (intgGtStep10 g0Impl hx)]
  refine integral_mono (intgGtStep10 pairIdentity hx) (intgGtStep10 g0Impl hx) fun a => ?_
  dsimp only
  split_ifs with h
  exacts [neg a h, by simpa using pos a (not_le.1 h)]
/-- 格元对应的基本滤过只取有限多个值。 原名 w357961.w925553.w647524。-/
theorem finiteElementRange (S : L) : (range (ofLatEl S).step).Finite :=
  (toFinite {⊤, S, ⊥}).subset (range_subset_iff.2 fun a => by rw [stepEqBot2]; split_ifs <;> simp)
/-- 把基本滤过上的次数积分化为该格元的次数。 原名 w357961.w925553.w401945。-/
theorem degreeOfElement {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : integratedDeg f (ofLatEl S) = f S := by
  have e : (fun a => f ((ofLatEl S).step a) - if a ≤ 0 then f ⊤ else 0) = (Ioc (0 : ℝ) 1).indicator fun _ => f S := by
    funext a
    rw [stepEqBot2]
    by_cases h₀ : a ≤ 0 <;> by_cases h₁ : a ≤ 1 <;> simp [indicator, h₀, h₁, h0, not_le.1, not_lt.2]
  rw [deg2 (intgGtStep10 h0 (finiteElementRange S)), e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 用两两相邻的左开右闭区间表示分段常值被积函数。 原名 w357961.w925553.w707575。-/
private theorem stepAsIndicators {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) {f : L → ℝ} (h0 : f ⊥ = 0) {a : ℝ} (ha : β 0 < a) :
    f (x.step a) = ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := by
  by_cases h : ∃ i : Fin n, a ∈ Ioc (β i.castSucc) (β i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hj' => ?_) _) (by simp), indicator_of_mem hi]
    · congr 1
      refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_))) (x.anti hi.2)
      exact Fin.castSucc_lt_iff_succ_le.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj))
    · have h₁ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj'.2))
      have h₂ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hj'.1.trans_le hi.2))
      exact hj (le_antisymm h₂ h₁)
  · have high : ∀ i, β i < a := fun i => by
      induction i using Fin.induction with
      | zero => exact ha
      | succ i ih => exact not_le.1 fun hi => h ⟨i, ih, hi⟩
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _, hx a, ← h0]
    congr 1
    exact le_bot_iff.1 (iSup₂_le fun i hi => absurd hi (high i).not_ge)
/-- 按分点求和，将积分化成区间长度乘截面的次数。 原名 w357961.w925553.w356603。-/
theorem degreeAsFiniteSum {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β) (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite) {f : L → ℝ}
    (h0 : f ⊥ = 0) :
    integratedDeg f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have int : ∀ (u v c : ℝ), Integrable ((Ioc u v).indicator fun _ => c) := fun u v c =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have e : ∀ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) =
      ((Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a) +
      ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := fun a => by
    rcases le_or_gt a (β 0) with h | h
    · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => (hi.1.trans_le h).not_ge (hβ.monotone (Fin.zero_le _))) _, top_le_iff.1 (top.ge.trans (x.anti h))]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, not_le.1, not_lt.2]
    · rw [← stepAsIndicators hβ hx h0 h]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, h.not_ge, sub_eq_neg_add]
  rw [deg2 (intgGtStep10 h0 fin)]
  simp only [e]
  have isIntIff : Integrable fun a => (Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a :=
    (int _ _ _).sub (int _ _ _)
  rw [integral_add isIntIff (integrable_finsetSum _ fun i _ => int _ _ _),
    integral_sub (int _ _ _) (int _ _ _), integral_finsetSum _ fun i _ => int _ _ _]
  simp only [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  congr 1
  · rw [Real.volume_real_Ioc, Real.volume_real_Ioc, ← sub_mul, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_real_Ioc_of_le (hβ i.castSucc_lt_succ).le]
/-- 用半径平方控制秩测度下的二阶矩。 原名 w357961.w925553.w781910。-/
private theorem secondMomentLeRadius (x : L2F L) {f : ℝ → ℝ} (hf : ∀ a, f a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂x.rankMes ≤ ENNReal.ofReal (radius x ^ 2) := by
  rw [powEqInt, ofReal_integral_eq_lintegral_ofReal (memLpA x).integrable_sq (.of_forall fun a => sq_nonneg a)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hf a)
/-- 将正半轴上的实测度改写成非负扩展实数的尾积分。 原名 w357961.w925553.w788938。-/
private theorem tailMeasureComparison {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, g t = μ.real (s t)) : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * g t) ≤
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le (by simp))
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
/-- 对正参数处的截面秩加权积分，应用二阶矩估计。 原名 w357961.w925553.w204363。-/
theorem upperRankTail (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (secondMomentLeRadius x (f := fun a => max a 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      (by fun_prop) two_pos]
    refine tailMeasureComparison fun t ht => ?_
    rw [← rankstep]
    congr 1
    ext a
    simp [ht.not_ge]
  · rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]
/-- 对负参数处的余秩作对称的尾积分估计。 原名 w357961.w925553.w836956。-/
theorem lowerRankTail (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (secondMomentLeRadius x (f := fun a => max (-a) 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) (by fun_prop) two_pos]
    refine tailMeasureComparison fun t ht => ?_
    rw [← realEqStep2]
    congr 1
    ext a
    simp [ht.le.not_gt, lt_neg]
  · rcases le_total a 0 with h | h <;> simp [h]
end ValBotLiminfLe
end APF
end
end

/- P.M18542 → P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
   直接导入 P.M09775、P.M23373、P.M38654、P.M95519。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
end SMS
namespace FMS
open RMA SMS
variable {R : Type} [CommRing R] {M N : FMS.{u} R} {ι : Type} [Fintype ι]
section genCl
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
variable {φ : M.toSMS.Hom N.toSMS} (hφ : ∀ S : M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ
end genCl
/-- 验证子模态射的分量保持指定子模。 原名 w357961.w322504.w649977。-/
theorem appFixesSubmodule {𝒰 : Set (M.Sub Unit)} {φ : M.toSMS.Hom M.toSMS} (hφ : ∀ S : M.Sub ι, rank (φ.app ι S) = rank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.genCl 𝒰 ι) : φ.app ι S = S := by
  refine RLat.aEqB5 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app15 (ψ := Hom.idA _) h hB
  have h₁ := subApp hφ S B
  have h₂ := RLat.relBd4 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [RLat.supInfCommEq B S] at h₂
  linarith
section stepCan
variable {x x' : M.F} (h : L2F.IsOpp x x') (hm : x.mom1 = 0)
include h hm
end stepCan
end FMS
end APF
end
end

/- P.M31527 → P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
   直接导入 P.M70840、P.M36691、P.M00188、P.M80717、P.M82397。-/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L] {P : Sublattice L} {d : L → ℝ}
/-- 利用单调函数的区间积分控制增量。 原名 w357961.w925553.w501225。-/
theorem incrementLeIntegral {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := mulLeInt2 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this
/-- 将斜率目标函数在两端的差表示成秩的区间积分。 原名 w357961.w925553.w080978。-/
theorem envelopeIntegral {s : ℝ → L} (anti : Antitone s) (max : ∀ a, MaximizesSlope P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := subEqIntg (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => strictMonotoneLe (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith
/-- 取滤过在参数 a 处的截面，验证斜率最大化条件。 原名 w357961.w925553.w277100。-/
theorem pairingMaximizer (x : L2F L) (a : ℝ) : MaximizesSlope ⊤ (fun S => cPair (ofLatEl S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (pairingAfterRankPenalty x a S).1⟩
/-- 由锥上的配对不等式得到半径与秩平方根的乘积上界。 原名 w357961.w925553.w466033。-/
theorem pairingLeRadius (S : L) (x : L2F L) : cPair (ofLatEl S) x ≤ radius x * √(val S) := by
  have := matTop S ⊥ x
  rw [matEqZero16, sub_zero, RLat.supInfCommEq, RLat.subE3 bot_le, CRL.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 将单调截面族在两端分别截成顶和底，核对平方可积性。 原名 w357961.w925553.w007730。-/
theorem clipToFiltration {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    IsL2Fil fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have hAddEqZero : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨hAddEqZero, fun a => le_antisymm (le_iInf₂ fun b hb => hAddEqZero (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (intOnGtIoi hAddEqZero low high).1, (intOnGtIoi hAddEqZero low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)
section Cut
variable {s : ℝ → L} (hd : SlopeDomain P d) (anti : Antitone s) (max : ∀ a, MaximizesSlope P d a (s a)) {R : ℝ} {x : L2F L}
  (hx : LowS x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid
/-- 在截断区间内同时控制绝对配对和相对顶元的配对。 原名 w357961.w925553.w040626。-/
theorem clippedPairingBounds {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    cPair (ofLatEl (s a)) x ≤ d (s a) ∧ cPair (ofLatEl (s a)) x - cPair (ofLatEl ⊤) x ≤ d (s a) - d ⊤ := by
  have statement_eq_proof_type : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hvAux => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hvAux)]
  constructor
  · have e₁ := envelopeIntegral anti max h₂
    have e₂ := envelopeIntegral x.anti (pairingMaximizer x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : cPair (ofLatEl (s R)) x ≤ R * val (s R) := by
      refine (matBd49 _ (y := const R) fun b => ?_).trans_eq (by rw [matE, matEqMul, matIdEq])
      rcases le_or_gt b R with h | h
      · rw [constEqTop2 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [statement_eq_proof_type a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CRL.val_bot] at h₃
    linarith
  · have e₁ := envelopeIntegral anti max h₁.le
    have e₂ := envelopeIntegral x.anti (pairingMaximizer x) h₁.le
    rw [statement_eq_proof_type (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]
/-- 上界条件应用于截断滤过后给出半径控制。 原名 w357961.w925553.w784068。-/
theorem clipRadius (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) : radius x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, cPair (ofLatEl (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (clippedPairingBounds hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, matEqZero16, hd.bot]
  have neg : ∀ a ≤ 0, cPair (ofLatEl (x.step a)) x - cPair (ofLatEl ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (clippedPairingBounds hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), cPair (x.discretize δ 0 hδ) x ≤ B * radius (x.discretize δ 0 hδ) := fun δ hδ => by
    rw [degTopGt]
    refine (monotoneDegree (matEqZero16 x) hd.bot (hx.finiteRoundedRange hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.finiteRoundedRange hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.discretize (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (distLeMul _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(totalRank L)
  have sq : cPair x x ≤ B * radius x := le_of_tendsto_of_tendsto'
    (((contGtMat.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [matEqPow] at sq
  nlinarith [le_abs_self B, valNN x, abs_nonneg B]
end Cut
/-- 分别验证正负两个方向上带权截面秩的可积性。 原名 w357961.w925553.w447641。-/
theorem weightedTailIntegrable {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → L2F L} (hx : ∀ n, radius (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have measGt : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => strictMonotoneLe (ht h)
  have eNNRealLeB : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (radius (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (valNN _) (hx n) 2)))
  refine ⟨eNNRealLeB (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (measGt _ (x n).anti))
    (measurable_id.mul (measGt _ anti)) (fun a ha => mul_nonneg ha.le (padicNonneg _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => upperRankTail _, ?_⟩
  have neg := eNNRealLeB (fun n a => a * (totalRank L - val ((x n).step (-a)))) (fun a => a * (totalRank L - val (s (-a))))
    (fun n => measurable_id.mul (((measGt _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((measGt _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (leTopNonnegLe _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => lowerRankTail _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg
section Max
variable (hd : SlopeDomain P d) {h : L2F L} (max : ∀ a, MaximizesSlope P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB
/-- 用极限滤过的配对控制任一可行格元的次数。 原名 w357961.w925553.w489966。-/
theorem degreeLePairing {S : L} (hS : S ∈ P) : d S ≤ cPair (ofLatEl S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => strictMonotoneLe (inf_le_inf_left S (h.anti e))
  have botValBotGt : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := RLat.val_sup_add_val_inf (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := incrementLeIntegral (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) botValBotGt
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (strictMonotoneLe inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (padicNonneg (S ⊓ h.step n))
    have hAddEqZero : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, padicNonneg S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (RLat.val_sup_add_val_inf S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable hAddEqZero.intervalIntegrable, h₆]
    linarith
  have lim := (((tendstoGtStep6 h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (intgGtStep S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← stepE3] at lim
  exact ge_of_tendsto' lim bound
omit hB in
/-- 在极限滤过自身的截面上证明配对的反向界。 原名 w357961.w925553.w024006。-/
theorem pairingLeStepDegree (a : ℝ) : cPair (ofLatEl (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendstoGtStep6 h).sqrt).const_mul (radius h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := envelopeIntegral h.anti max hn
  have e₂ := envelopeIntegral h.anti (pairingMaximizer h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := pairingLeRadius (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (padicNonneg (h.step n))
  rw [hd.bot, CRL.val_bot] at h₃
  linarith
end Max
/-- 将有限值滤过的统一估计应用到单个格元的基本滤过。 原名 w357961.w925553.w798740。-/
theorem degreeLeRootRank (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (ofLatEl S) (finiteElementRange S) fun a => by rw [stepEqBot2]; split_ifs <;> assumption
  rwa [degreeOfElement h0, ← Real.sqrt_sq (valNN _), pow5] at this
/-- 存在平方可积滤过控制全部可行次数，并在截面上达到所需界。 原名 w357961.w925553.w726447.w501296。-/
theorem SlopeDomain.realizingFiltration (hd : SlopeDomain P d) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) :
    ∃ h : L2F L, (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = cPair (ofLatEl (h.step a)) h) ∧
      radius h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.slopeFiltration
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → L2F L := fun n => .ofIsFil _ (clipToFiltration anti left (pos n).le)
  have exComputableCase : ∀ n, LowS (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, radius (x n) ≤ |B| := fun n => clipRadius hd anti max (exComputableCase n) (mid n) (pos n) hB
  have int := weightedTailIntegrable anti norm mid
  let h : L2F L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ cPair (ofLatEl S) h := fun S hS =>
    degreeLePairing (h := h) hd max (fun _ => degreeLeRootRank hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (pairingLeStepDegree (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.truncate (n + 1 : ℕ) = x n := fun n => by
    refine L2F.ext (funext fun a => ?_)
    rw [stepE, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendstoGtDist2 h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))
end ValBotLiminfLe
end APF
end
end

/- P.M42501 → P.Framework.SubmoduleSystems.CAT0Geometry.PolynomialMvPolynomial
   直接导入 P.M17602、P.M31527、P.M64749、P.M64211、P.M44549。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 取次数不为负无穷的格元，核对其子格结构和超模性。 原名 w357961.w560912.w203559.w766138。-/
private theorem DegBot.finiteDegreeLattice {deg : L → EReal} (hd : DegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
/-- 由上半连续性控制极限格元的扩展实数次数。 原名 w357961.w560912.w203559.w105734。-/
private theorem DegBot.upperLimitDegree {deg : L → EReal} (hd : DegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RLat.rkDist S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RLat.metSpace (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, isOpenMemTarget⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (isOpenMemTarget (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
/-- 构造实现次数条件且半径受控的滤过。 原名 w357961.w560912.w203559.w351473。-/
theorem DegBot.upperSemicontinuityBound {deg : L → EReal} (hd : DegBot deg) (B : ℝ) (hB : ∀ x : L2F L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2F L, DegMat deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.finiteDegreeLattice
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2F L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLiminfLe.SlopeDomain P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c isOpenMemTarget => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.upperLimitDegree fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := isOpenMemTarget ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLiminfLe.degreeLeRootRank h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.realizingFiltration hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
/-- 有限实数和嵌入扩展实数后等于逐项嵌入之和。 原名 w357961.w560912.v895692。-/
private theorem sumCoeEReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
/-- 在秩距离诱导的度量下验证次数函数的上半连续性。 原名 w357961.w560912.w351473。-/
theorem upperSemicontinuityBound (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L), Antitone S →
      (∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2F L, DegMat deg h := by
  refine (DegBot.upperSemicontinuityBound ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDeg f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLiminfLe.degreeAsFiniteSum hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matE, degTopGt, sum _ (ValBotLiminfLe.matEqZero16 z), top3]
    simp only [matE z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← sumCoeEReal, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2F L}
end L2F
end APF
end
end

/- P.M75980 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
   直接导入 P.M84332。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
/-- 平凡的 Frobenius 数据对应的度数为一。 原名 w357961.w904492.w143928.w942178。-/
theorem trivialFrobeniusDegree (f : ℕ) : (ackMem K).Q f = 1 := by simp [Q, ackMem]
end Frobenius
end BinFm
end APF
end
end

/- P.M67268 → P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
   直接导入 P.M74183。-/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ : Type}
namespace ExpDep
end ExpDep
/-- 将联合熵与边缘熵之差用二元熵项控制。 原名 w357961.w080701.w956931。-/
theorem conditionalEntropyBound {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pairV Z Z') - H Z' ≤ Real.binEntropy (eventProb fun ω => Z ω ≠ Z' ω) + (eventProb fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h h'
  have binEntropyBound := ContDifferentiable.binBd4 (fun x : ExpDep.SzCarrier2 I => Z (extendZero I x)) (fun x => Z' (extendZero I x)) id h.finFldRange.toFinset
    fun x => by simp
  have log : Real.log h.finFldRange.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finFldRange ▸ hN))
  rw [ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI'),
    ExpDep.szCarrier2 (ExpDep.dependsOn9 hI hI') fun x => x.1 ≠ x.2]
  exact binEntropyBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ContDifferentiable.valNonneg6 _)))
end APF.ResGeo
end
end

/- P.M86677 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
   直接导入 P.M75980、P.M76010、P.M41742。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
/-- 直接展开平凡 Frobenius 数据的向下映射。 原名 w357961.w904492.w143928.w523187。-/
theorem trivialFrobeniusDown (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end

/- P.M28661 → P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
   直接导入 P.M98568、P.M97326、P.M98928、P.M64917。-/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 按步数对两个递推式归纳，核对格盒的定义。 原名 w357961.w080701.w983534。-/
private theorem boxesAgree (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
/-- 展开下一步的有限张成，按步数从格盒公式转到距离上界公式。 原名 w357961.w080701.w449330。-/
private theorem nextSpanAsDistance (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, boxesAgree, add52, Nat.cast_succ]
/-- 点列的逐项距离控制有限张成后的距离。 原名 w357961.w080701.w178317。-/
theorem spanDistanceBound (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanList u N) (spanList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanList, succBoxMem] using h0
  | succ n =>
    rw [nextSpanAsDistance, nextSpanAsDistance]
    exact distLeR3 n fun i hi => h i (Nat.lt_succ_of_le hi)
end Cone
section G
variable {X : Type} [MulAction MixRen X] {Γ Δ Θ : Type}
variable [MetricSpace X] [RMA X] [CAT0 X]
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 对稳定子不动部分的投影验证不交重命名条件。 原名 w357961.w080701.w390182。-/
theorem projectedDisjointRenaming {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end

/- P.M38925 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound
   直接导入 P.M49649。-/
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
/-- 把点处的积分量写成基本滤过的锥配对。 原名 w357961.w904492.w657597.w336376。-/
theorem evaluationPairing {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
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

/- P.M40893 → P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct
   直接导入 P.M68071、P.M47387、P.M18542、P.M12953。-/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 群作用下相应的单位指标子模保持不变。 原名 w357961.w080701.w607968。-/
theorem fixedUnderAction {g : MixRen} {I J : Finset MAI} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepSubspsOn PathP.FSF W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_step_eq_step_move g x a hx, on.moveEqX hg hd]
/-- 移动变量后仍满足不交重命名条件。 原名 w357961.w080701.w494930。-/
theorem movedDisjointRenaming {I : Finset MAI} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.genCl (stepSubspsOn PathP.FSF W.F I) Unit) : RenamingDisjoint I y := fun g _ hg hd =>
  L2F.ext (funext fun t =>
    FMS.appFixesSubmodule (W.rank_act g Unit) (fun _ hU => fixedUnderAction hg hd.symm hU) (h t))
variable [W.IsDense]
end APF.ResGeo
end
end

/- P.M75561 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
   直接导入 P.M96835、P.M38925。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section PadicPure
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limInProof_3 : SatF M) (c c' : SaturatedFil M)
include hg
/-- 把给定纤维上的取值化成锥配对。 原名 w357961.w904492.w657597.w460896。-/
theorem SatF.evaluationAsPairing {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have rk : FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := 𝔟.tendstoUniqueEq fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPPoly4 := 𝔟.evaluationPairing hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd2 hg, L2F.matE26, L2F.matIdEq, FMS.subCardEq, rk] at mvPPoly4
  exact add_right_cancel mvPPoly4
end PadicPure
end BinFm
end APF
end
end

/- P.M44795 → P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
   直接导入 P.M80661。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ : Type}
/-- 选择混合重命名群元素将第一组变量送到第二组。 原名 w357961.w080701.w565168.w515402。-/
theorem transportVariables [Fintype Γ] {E E' : MSS → Γ} (h : LocU E) (h' : LocU E') : ∃ g : MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 验证给定变量集在重命名操作下保持不变。 原名 w357961.w080701.w565168.w948667。-/
theorem fixedVariables {g : MixRen} {Z : MSS → Γ} {E : MSS → Δ} (h : DetBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)
variable {K : Type} [Field K] {W : GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}
/-- 组合子模的距离估计。 原名 w357961.w080701.w565168.w208704。-/
theorem submoduleDistance {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (h : LocU (pairV E E'))
    (hd : dist (RMA.box (x (fun ω => E ω + E' ω)) (y E')) (RMA.box (x E) (y E')) ≤ δ) : DistSm δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := transportVariables h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + E' ω := (hi.mvPDvdEval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd
/-- 将分离条件转为独立变量上的距离界。 原名 w357961.w080701.w565168.w400172。-/
theorem independentDistance [Fintype Δ] {x : (MSS → Γ) → W.M.F} {y : (MSS → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MSS → Γ} {X : MSS → Δ} (h : LocU (pairV E X))
    (hd : dist (RMA.box (x (fun ω => E ω + f (X ω))) (y X)) (RMA.box (x E) (y X)) ≤ δ) (X' : MSS → Δ) (hX' : LocU X') :
    IndepDist δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := transportVariables h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + f (X ω) := (hi.mvPDvdEval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd
/-- 比较投影向量及其群平移的距离。 原名 w357961.w080701.w565168.w555288。-/
theorem movedProjectionDistance {g : MixRen} {Z : MSS → Δ} (h : DetBy Z (moveVar g Z)) (h' : DetBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • stabProj Z v) (stabProj Z v) ≤ dist (g • v) v := by
  rw [loc3, ← projMonoEq h h']
  simpa [stabProj] using (CAT0.lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul (g • v) v
/-- 投影到稳定子不动子空间后得到不动向量。 原名 w357961.w080701.w565168.w348128。-/
theorem projectionFixed (Z : MSS → Δ) (v : W.M.F) : StabFix Z (stabProj Z v) := (projE (smMatCl Z).1 (smMatCl Z).2 v).1
/-- 标量乘法保持稳定子的不动性。 原名 w357961.w080701.w565168.w979112。-/
theorem smulFixed {Z : MSS → Δ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
end APF.ResGeo.InjNat
end
end

/- P.M47483 → P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
   直接导入 P.M98024。-/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K]
/-- 用秩为一的完备格描述各点的取值、常值提升、次数与交的损失。 原名 w357961.w080701.w326873。-/
structure EvaluationLattice (M : FMS.{0} K) (hM : M.mass = 1) where
  S : Type
  [rk : CRL S]
  hOneIdentity_3 : totalRank S = 1
  ev : K → S →o M.Sub Unit
  evalEqEval2 : ∀ s x, val (ev s x) = val x
  specMapIdentity_4 : ∀ s, ev s ⊤ = ⊤
  coeffEqSupp : BoundedLatticeHom (M.Sub Unit) S
  hUIdentity : ∀ s U, ev s (coeffEqSupp U) = U
  dg : S → ℝ≥0∞
  valEqZero43 : ∀ U, dg (coeffEqSupp U) = 0
  cBd2 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => RLat.rkDist (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toSMS.Hom M.toSMS, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ.app ι A) = FMS.rank A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : BinFm.Data M k), ∃ h : L2F S,
    (∀ s a, ev s (h.step a) = ((D.h hM).fiber (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).rHEqSupp ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = L2F.ofLatEl (U v)) →
      (∀ v, D.g v = BinFm.toZeroMat (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ cPair (L2F.ofLatEl x) h
/-- 从剩余类模型的秩格域取得完备秩格结构。-/
instance EvaluationLattice.inst_rk {M : FMS.{0} K} {hM : M.mass = 1} (q : EvaluationLattice M hM) : CRL q.S := q.rk
namespace EvaluationLattice
variable {M : FMS.{0} K} {hM : M.mass = 1} (L : EvaluationLattice M hM)
/-- 沿秩保持的取值映射推送滤过。 原名 w357961.w080701.w326873.w649606。-/
def evaluatedFiltration (s : K) (ξ : L2F L.S) : M.F := L2F.mapRank (L.ev s) (L.evalEqEval2 s) (L.specMapIdentity_4 s) ξ
/-- 以非负扩展实数积分定义滤过的总次数。 原名 w357961.w080701.w326873.w991640。-/
def degreeIntegral (ξ : L2F L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
/-- 借取值映射保持秩和常值恒等式核对提升后的秩。 原名 w357961.w080701.w326873.w024155。-/
theorem rankConstantLift (U : M.Sub Unit) : val (L.coeffEqSupp U) = val U := by rw [← L.evalEqEval2 0, L.hUIdentity]
/-- 对常值嵌入应用秩保持的滤过映射。 原名 w357961.w080701.w326873.w291354。-/
def constantLift (x : M.F) : L2F L.S :=
  L2F.mapRank (⟨L.coeffEqSupp, OrderHomClass.mono L.coeffEqSupp⟩ : M.Sub Unit →o L.S) L.rankConstantLift L.coeffEqSupp.map_top' x
variable {ι : Type} [Fintype ι]
/-- 取平均距离平方的一半，再加入次数惩罚。 原名 w357961.w080701.w326873.w707904。-/
def penalizedDistance (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evaluatedFiltration (ν i) ξ) ^ 2) / 2 + ϑ * (L.degreeIntegral ξ).toReal
/-- 取平均锥配对并扣除次数项。 原名 w357961.w080701.w326873.w357619。-/
def penalizedPairing (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, cPair (z i) (L.evaluatedFiltration (ν i) ξ)) - ϑ * (L.degreeIntegral ξ).toReal
/-- 要求次数有限，且目标值不大于任一有限次数竞争者。 原名 w357961.w080701.w326873.v210510。-/
def MinimizesDistance (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : Prop :=
  L.degreeIntegral ξ ≠ ∞ ∧ ∀ ζ, L.degreeIntegral ζ ≠ ∞ → L.penalizedDistance ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.penalizedDistance ν ϑ z ζ
end EvaluationLattice
end APF.ResGeo
end
end

/- P.M47344 → P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift
   直接导入 P.M82466、P.M50206。-/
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
/-- 对两个有限非负扩展实数，把实部之和映回原和。 原名 w357961.w904492.w362699.w433613。-/
private theorem ofRealAddFinite {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
/-- 在一点取值后，交的秩不小于原交的秩。 原名 w357961.w904492.w362699.w103737。-/
theorem meetRankAtPoint (x y : monEnd2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (evalEqEval2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))
/-- 用次数修正项控制多个点上取交时损失的秩。 原名 w357961.w904492.w362699.drop。-/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x + rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (meetRankAtPoint x y s)
  rw [← ofRealAddFinite hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBd25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqEval x hx hη).and (genEqEval y hy hη)).exists
  obtain ⟨matrixCons, subringInProof_24⟩ := genBd7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FMS.rank (M := M) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)) - (𝔞.degLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffMonotone ..).1 casesZero s
    have h₂ := (iffMonotone ..).1 ny s
    simp only [gen, SatF.at, Frobenius.trivialFrobeniusDown] at h₁ h₂
    have h₃ := addBd35 (x.1 s) (𝔞.fiber (homCoords s)) (y.1 s) (𝔟.fiber (homCoords s))
    have h₄ := (abs_le.1 (subBd (x.1 s ⊓ y.1 s) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)))).2
    have h₅ := (abs_le.1 ((subBd _ _).trans subringInProof_24)).1
    rw [gen7] at h₅
    rw [← FMS.subCardEq]
    linarith [valNonneg8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homCoords s) ⊔ 𝔟.fiber (homCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), subringInProof_24.trans (by linarith), ?_⟩
  simp only [Frobenius.trivialFrobeniusDegree, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SatF.drop ha hb T]
end BiSupIoi
end BinFm
end APF
end
end

/- P.M78089 → P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
   直接导入 P.M33392、P.M46035、P.M87063、P.M26432。-/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {y z : A.M.F}
/-- 对充分大的有限字母表建立子模生成性质。 原名 w357961.v746865.w118358。-/
theorem eventuallyGenerated {S : A.M.Sub ι} (h : A.StepGen S) :
    ∀ᶠ I : Finset MAI in atTop, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elimFin hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
/-- 对全部后继指标选取一致的有限生成起点。 原名 w357961.v746865.w152852.w086469。-/
theorem IsFinGenerated.uniformGeneratingIndex (h : A.IsFinGenerated y) :
    ∃ I : Finset MAI, ∀ I' ⊇ I, ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MAI in atTop, ∀ S ∈ Set.range y.step, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => eventuallyGenerated (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
end AGG
end APF
end
end

/- P.M09622 → P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
   直接导入 P.M47483、P.M71103。-/
section
open MeasureTheory
open scoped NNReal BigOperators
namespace APF.ResGeo.ExpectConst
open RMA
variable {L : Type*} [CRL L] {x z : L2F L} {R ϑ : ℝ} {r : ℕ}
/-- 检查零滤过满足任意非负截断半径的步长要求。 原名 w357961.w080701.w936444.w624076。-/
theorem zeroStepBound (hR : 0 ≤ R) : StepH (0 : L2F L) R :=
  ⟨L2F.constEqTop2 (neg_nonpos.2 hR), fun _ ha => L2F.constEqBot3 (hR.trans_lt ha)⟩
/-- 由截面的有界性限制滤过半径。 原名 w357961.w080701.w936444.w152656。-/
theorem boundedStepRadius (hL : totalRank L = 1) (hR : 0 ≤ R) (hx : StepH x R) : radius x ≤ R := by
  have := L2F.powBd60 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2
/-- 借秩归一化和配对界估计绝对值。 原名 w357961.w080701.w936444.w188553。-/
theorem elementPairingBound (hL : totalRank L = 1) (S : L) (x : L2F L) : |cPair (L2F.ofLatEl S) x| ≤ radius x :=
  (matLeMul _ _).trans (mul_le_of_le_one_left (valNN x) (oneBd3 hL S))
/-- 一阶矩的绝对值不超过半径。 原名 w357961.w080701.w936444.w491130。-/
theorem firstMomentBound (hL : totalRank L = 1) (x : L2F L) : |x.mom1| ≤ radius x := by
  simpa [L2F.topEqConst, L2F.matEqMul] using elementPairingBound hL ⊤ x
/-- 把等间隔滤过的配对化为常数项和各截面的有限和。 原名 w357961.w080701.w936444.w880064。-/
theorem pairingStepSum (hValuePos_4 : 0 < ϑ) (hz : StepStep z ϑ (r * ϑ)) (u : L2F L) :
    cPair z u = -(r * ϑ) * u.mom1 + ϑ * ∑ v : Fin (2 * r), cPair (L2F.ofLatEl (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have msLeVolume := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => L2F.intervalGtMat z u _ _
  have iteratedPreimage : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, cPair (L2F.ofLatEl (z.step a)) u =
      ϑ * cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hValuePos_4, div_le_iff₀ hValuePos_4]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [L2F.mat60 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => iteratedPreimage k, msLeVolume]
  congr 2 <;> push_cast <;> ring
/-- 离散化后各截面在指定网格间保持常值。 原名 w357961.w080701.w936444.w433358。-/
theorem discretizedGrid (hValuePos_4 : 0 < ϑ) (hz : StepH z R) (hr : R ≤ r * ϑ) : StepStep (z.discretize ϑ 0 hValuePos_4) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hValuePos_4.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [L2F.inlEqStep, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hValuePos_4] at this
    rw [sub_zero]
    linarith
end APF.ResGeo.ExpectConst
end

/- P.M24748 → P.Framework.SubmoduleSystems.L2Filtrations.GenCondition
   直接导入 P.M47344、P.M50206、P.M95519。-/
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
/-- 在平凡 Frobenius 数据处化简各点的取值。 原名 w357961.w904492.w362699.w293214。-/
theorem trivialFrobeniusValue (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial, Frobenius.trivialFrobeniusDown, Frobenius.trivialFrobeniusDegree]
/-- 射影点的两种齐次坐标描述给出相同纤维。 原名 w357961.w904492.w362699.w125893。-/
theorem fiberAtCoordinate : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]
/-- 把平凡 Frobenius 情形的取值改写成基本滤过配对。 原名 w357961.w904492.w362699.w002588。-/
theorem trivialValuePairing {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [trivialFrobeniusValue, SatF.evaluationAsPairing (matNeZero4 _) _ h₀ h₁, fiberAtCoordinate, SatF.at, Frobenius.trivialFrobeniusDown]
end Level
namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}
/-- 由取值子模确定点处的锥配对。 原名 w357961.w904492.w362699.w266745.v225305。-/
theorem pointwisePairing {c : monEnd2 (Frobenius.ackMem K) M → ℝ} (h : Gen4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : monEnd2 (Frobenius.ackMem K) M) : c x = cPair (L2F.ofLatEl (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBoundInProof : ∀ S T : M.Sub Unit, cPair (L2F.ofLatEl S) z - cPair (L2F.ofLatEl T) z ≤ radius z * √(rkDist S T) := fun S T => by
    rw [matE _ z, matE _ z, ← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact matLeDist ..
  have fib : Tendsto (fun n => rkDist (x.1 s) ((𝔞 n).at (Frobenius.ackMem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => (iffMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtTop5 lim) ?_
  simpa only [trivialValuePairing _ _ _ h₀ h₁] using tendstoGtTop79 (c := fun S => cPair (L2F.ofLatEl S) z) evalBoundInProof fib
end Gen4
end BiSupIoi
end BinFm
end APF
end
end

/- P.M84529 → P.Framework.SubmoduleSystems.L2Filtrations.OnePointDrop
   直接导入 P.M82466、P.M24748。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
/-- 从生成元上界的存在性中取出选定见证的性质。 原名 w357961.w904492.w775528.w950000。-/
private theorem integralGeneratorSpec (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
/-- 控制生成映射下并与交的次数以及各评价点的损失。 原名 w357961.w904492.w775528.drop。-/
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y :=
  BiSupIoi.drop x y T
/-- 把点处的积分条件改写成基本滤过的配对。 原名 w357961.w904492.w775528.w460896。-/
theorem evaluationAsPairing (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : monEnd2 (Frobenius.ackMem K) M) : intSubr s z x = cPair (L2F.ofLatEl (x.1 s)) z := (integralGeneratorSpec s z).pointwisePairing h₀ h₁ x
end monEnd2
end BinFm
end APF
end
end

/- P.M14359 → P.Framework.SubmoduleSystems.L2Filtrations.MonotoneMapRelIff
   直接导入 P.M84529、P.M75643。-/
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
/-- 诱导映射保持两个子模的交。 原名 w357961.w904492.w775528.w646605。-/
theorem homMeet (x y : monEnd2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RLat.aEqB3 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [sMonAppEq]
  exact tendsto_nhds_unique (tendstoGt2 _ _)
    ((tendstoGt2 x y).congr fun s => ((congrArg val (φ.appE _ _)).symm.trans (hφ _)).symm)
/-- 诱导映射保持两个子模的并。 原名 w357961.w904492.w775528.w645784。-/
theorem homJoin (x y : monEnd2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RLat.aEqB3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := RLat.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  rw [← homMeet, sMonAppEq, sMonAppEq, sMonAppEq] at this
  rw [sMonAppEq]
  linarith [RLat.val_sup_add_val_inf x y]
/-- 诱导映射后的次数不大于原次数。 原名 w357961.w904492.w775528.w642733。-/
theorem degreeUnderHom (x : monEnd2 Λ M) : rHEqSupp (hom φ hφ x) ≤ rHEqSupp x :=
  MulInfNeCofinite.curBd fun _ _ 𝔟 h => ⟨_, MulInfNeCofinite.appApp φ hφ h, (𝔟.iffSupCongr φ hφ).2.2.le⟩
end Hom
section monotoneInProof_97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotoneInProof_97
section LaxHom
variable {N : FMS.{0} K} (d : FMS.LaxHom M N)
end LaxHom
end monEnd2
end BinFm
end APF
end
end

/- P.M74204 → P.Framework.BinaryFormFiltrations.SaturatedFamilies.SimpleLim
   直接导入 P.M57396。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
open monEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
/-- 核对单个格元的基本滤过满足子模列条件。 原名 w357961.w904492.w398523.w846945。-/
theorem singleElementSubmodule {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]
/-- 对基本滤过计算总次数。 原名 w357961.w904492.w398523.w026904。-/
theorem degreeAtSingle {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : TotalTop N z (L2F.ofLatEl x) = sMonReal N z x := by
  rw [(singleElementSubmodule hx).ioiDeg5, L2F.stepIocEq (sMonEqZero3 N z)]
end OfLeInf
end BinFm
end APF
end
end

/- P.M95702 → P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint
   直接导入 P.M77331、P.M98024、P.M52771。-/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
variable {N z} {h h' : monEnd Λ M}
/-- 合并各点的局部项与全局次数修正。 原名 w357961.w904492.w628217.w421156.v745285。-/
theorem DegMat.sumLocalPairings (H : DegMat N z h) {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) :
    ∑ v ∈ N, monEnd2.intSubr v (z v) x - x.rHEqSupp.toReal ≤ cPair (L2F.ofLatEl x) h :=
  (OfLeInf.degreeAtSingle N z hx).ge.trans (H.le _ (OfLeInf.singleElementSubmodule hx).transNeReal)
end monEnd
end BinFm
end APF
end
end
