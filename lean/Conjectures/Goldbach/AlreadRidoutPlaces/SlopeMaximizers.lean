import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.RankLattices

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 在完备秩格上最大化次数减去秩的倍数。先在可微点达到上确界，再取左极限构造反单调滤过。 -/

/- P.M70840 → P.CellFunctionalCalculus.SlopeMaximisers.IioBotMem
   直接导入 P.M50206。-/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RLat
variable {L : Type*} [CRL L]
/-- 要求子格含两端，次数函数有上界、满足超模不等式，并在秩距离下上半连续。 原名 w357961.w925553.w726447。-/
structure SlopeDomain (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  existsIdealWellFoundedGt : ∀ T c, (∀ ε > 0, ∃ S ∈ P, rkDist S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C
/-- 在子格上最大化次数与秩的指定倍数之差。 原名 w357961.w925553.w426577。-/
def MaximizesSlope (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S
/-- 取上述目标函数在子格上的上确界。 原名 w357961.w925553.w010004。-/
def slopeEnvelope (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)
variable {P : Sublattice L} {d : L → ℝ}
/-- 由超模不等式和两点的最优性推出较大参数的解包含于较小参数的解。 原名 w357961.w925553.w426577.le。-/
theorem MaximizesSlope.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : MaximizesSlope P d a S) (hS' : MaximizesSlope P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [val_sup_add_val_inf S' S]
  rw [h₄] at h₁
  refine aLeB (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith
/-- 利用阿基米德性排除正数的自然数倍一致有界。 原名 w357961.w925553.w900554。-/
private theorem nonposOfBoundedMultiples {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)
namespace SlopeDomain
variable (hd : SlopeDomain P d)
include hd
/-- 将秩距离收敛及次数的下界传递到极限。 原名 w357961.w925553.w726447.w005579。-/
theorem limitMemAndDegree {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => rkDist (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.existsIdealWellFoundedGt T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩
/-- 由次数上界和总秩有限得到目标函数有上界。 原名 w357961.w925553.w726447.v095873。-/
theorem objectiveBounded (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * totalRank L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CRL.padicNonneg S)
  have h₂ := mul_le_mul_of_nonneg_left (CRL.leTopNonnegLe S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith
/-- 每个可行元素的值不超过上确界。 原名 w357961.w925553.w726447.w283286。-/
theorem objectiveLeEnvelope (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ slopeEnvelope P d a :=
  le_csSup (hd.objectiveBounded a) ⟨S, hS, rfl⟩
/-- 对任意正误差取一个逼近上确界的元素。 原名 w357961.w925553.w726447.w409602。-/
theorem existsNearMaximizer (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, slopeEnvelope P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (slopeEnvelope P d a) hε)
  exact ⟨S, hS, h⟩
/-- 秩非负使目标值随参数反单调，取上确界保留该性质。 原名 w357961.w925553.w726447.w153891。-/
theorem envelopeAntitone : Antitone (slopeEnvelope P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CRL.padicNonneg S)) _).trans (hd.objectiveLeEnvelope a hS)
/-- 由左右两侧的差商控制近似最优元素的秩。 原名 w357961.w925553.w726447.w678573。-/
theorem rankNearDerivative {a r : ℝ} (h : HasDerivAt (slopeEnvelope P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, slopeEnvelope P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS isOpenMemTarget => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.objectiveLeEnvelope (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (slopeEnvelope P d (a + t) - slopeEnvelope P d a - t * -r)]
  · have := hd.objectiveLeEnvelope (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (slopeEnvelope P d (a + -t) - slopeEnvelope P d a - -t * -r)]
/-- 同时控制近似最优解的交与并的秩，使两个解之间的秩距离趋小。 原名 w357961.w925553.w726447.w615554。-/
theorem nearMaximizerDistance {a : ℝ} (h : DifferentiableAt ℝ (slopeEnvelope P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, slopeEnvelope P d a - ε < d S - a * val S → slopeEnvelope P d a - ε < d T - a * val T →
      rkDist S T < η := by
  obtain ⟨ε, hε, isOpenMemTarget⟩ := hd.rankNearDerivative (a := a) (r := -deriv (slopeEnvelope P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, val_sup_add_val_inf, mul_add]
  have h₅ := hd.objectiveLeEnvelope a (P.sup_mem hS hT)
  have h₆ := hd.objectiveLeEnvelope a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (isOpenMemTarget _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (isOpenMemTarget _ (P.inf_mem hS hT) (by linarith))
  rw [rkDist]
  linarith [h₇.2, h₈.1]
/-- 在可微点取逼近上确界的序列，由完备性得到最大元见证。 原名 w357961.w925553.w726447.w155067。-/
theorem attainedAtDifferentiable {a : ℝ} (h : DifferentiableAt ℝ (slopeEnvelope P d) a) : ∃ S, MaximizesSlope P d a S := by
  choose S hS isOpenMemTarget using fun n : ℕ => hd.existsNearMaximizer a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hTendstoGtSub := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exLimSig S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.nearMaximizerDistance h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hTendstoGtSub.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [isOpenMemTarget m, hk m hm])
      (by linarith [isOpenMemTarget n, hk n hn])⟩
  have hTendstoIdentity_19 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => subBd _ _) hT)
  have := hd.limitMemAndDegree (u := fun n : ℕ => slopeEnvelope P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [isOpenMemTarget n]⟩) hT ((hTendstoGtSub.const_sub _).add (hTendstoIdentity_19.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.objectiveLeEnvelope a hU, this.2]⟩
/-- 利用单调实函数几乎处处可微，推出取到最优值的参数稠密。 原名 w357961.w925553.w726447.w022074。-/
theorem denseAttainment : Dense {a | ∃ S, MaximizesSlope P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.envelopeAntitone.neg.ae_differentiableAt] with a ha
  exact hd.attainedAtDifferentiable (differentiableAt_neg_iff.1 ha)
/-- 对稠密集上小于给定参数的解取下确界，获得该参数的最优解。 原名 w357961.w925553.w726447.w228131。-/
theorem leftLimitMaximizes {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, MaximizesSlope P d b (m b)) (a : ℝ) :
    MaximizesSlope P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have ballContinuousAt := CRL.isGLBGt dir
  rw [iInf_subtype''] at ballContinuousAt
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at ballContinuousAt ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have hTendstoIdentity_19 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (strictMonotoneLe (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (strictMonotoneLe (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have hTendstoEqBy_8 : Tendsto (fun b => rkDist (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ hTendstoIdentity_19.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (subE3 (le b hb)).symm.trans (supInfCommEq _ _)
  have hTendstoEqTendstoNhdsWithinOf : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.limitMemAndDegree (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b (hb : b ∈ G ∩ Iio a) => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) hTendstoEqBy_8
      (((hTendstoEqTendstoNhdsWithinOf.mul_const _).const_sub _).add (hTendstoEqTendstoNhdsWithinOf.mul hTendstoIdentity_19))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩
/-- 在全实轴上组装反单调左连续的最优解族，并核对其上、下确界。 原名 w357961.w925553.w726447.v480167。-/
theorem slopeFiltration : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, MaximizesSlope P d a (s a) := by
  have hG := hd.denseAttainment
  generalize hG' : {a | ∃ S, MaximizesSlope P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, MaximizesSlope P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.leftLimitMaximizes hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CRL.aEqTop ?_, CRL.aEqBot ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (nonposOfBoundedMultiples (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [totalRank]
    linarith [hC _ (max (-n)).1]
  · refine nonposOfBoundedMultiples (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CRL.val_bot] at h₁
    linarith [hC _ (max n).1]
end SlopeDomain
end ValBotLiminfLe
end APF
end
end
