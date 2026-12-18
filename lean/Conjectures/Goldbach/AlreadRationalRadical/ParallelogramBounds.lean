import Conjectures.Goldbach.AlreadRationalRadical.LabelledTensors
import Conjectures.Goldbach.AlreadRationalRadical.JointRankEstimates
import Conjectures.Goldbach.AlreadRationalRadical.TensorProducts

/-! 通过平行四边形等式与距离平方估计分析可加运算的几何性质。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType16 {T:Sort*} (_:T) := T

/- P.M07387 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L] {s s':ℝ → L} {x y:L2F L}
/-- 要求AntiAnti含anti及low -/
structure AntiAnti (s:ℝ → L):Prop where
  anti:Antitone s
  low: ∃ a, s a = ⊤
  high: ∃ a, s a = ⊥
/-- 化简得AntiAnti x.step -/
theorem LowS.ofapplyA {R:ℝ} (h:LowS x R):AntiAnti x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R+1, h.high _ (by simp)⟩⟩
/-- 阶梯滤过中有AntiAnti x.step -/
theorem stepA2 (h:(range x.step).Finite):AntiAnti x.step :=
  let ⟨_, hR⟩ := exHxStep h
  hR.ofapplyA
/-- 选取R控制0 -/
theorem AntiAnti.filterLePow (h:AntiAnti s): ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]
/-- 化简传递AntiAnti条件 -/
theorem AntiAnti.midFldGt (h:AntiAnti s) (c:ℝ):AntiAnti fun a => s (a-c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a+c, by simpa⟩, ⟨b+c, by simpa⟩⟩
/-- 改写传递AntiAnti条件 -/
theorem AntiAnti.degLeN (h:AntiAnti s) (h':AntiAnti s'):AntiAnti fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filterLePow
  obtain ⟨R', -, optionEquivLeftNeAeval, -⟩ := h'.filterLePow
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), optionEquivLeftNeAeval _ (min_le_right _ _), inf_idem]
/-- 改写传递AntiAnti条件 -/
theorem AntiAnti.smEqTop (h:AntiAnti s) (h':AntiAnti s'):AntiAnti fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.filterLePow
  obtain ⟨R', -, -, hAnti⟩ := h'.filterLePow
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), hAnti _ (le_max_right _ _), sup_idem]
/-- 用差定义subMemL -/
def subMemL (s:ℝ → L) (a:ℝ):ℝ := val (s a)-if a < 0 then totalRank L else 0
/-- 反证证subMemL s可积 -/
theorem AntiAnti.intgSubMem (h:AntiAnti s):Integrable (subMemL s) := by
  obtain ⟨R, hR, low, high⟩ := h.filterLePow
  have h₁:Antitone fun a => val (s a) := fun a b e => RLat.strictMonotoneLe (h.anti e)
  have h₂:Antitone fun a:ℝ => if a < 0 then totalRank L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, CRL.ordNonneg, le_rfl]
  have int:IntegrableOn (subMemL s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [subMemL, low a (not_le.1 h).le, ite_eq_left (by linarith), totalRank, sub_self]
  · rw [subMemL, high a (not_le.1 h).le, ite_eq_right (by linarith), CRL.val_bot, sub_self]
/-- 环化简，将rel化为差 -/
theorem relEqSubMem4 (s s':ℝ → L) (a:ℝ):rel (s a) (s' a) = subMemL s a-subMemL (fun a => s a ⊓ s' a) a := by
  rw [rel, subMemL, subMemL]; ring
/-- 环化简，将rel化为差 -/
theorem relEqSubMem3 (s s':ℝ → L) (a:ℝ):rel (s a) (s' a) = subMemL (fun a => s a ⊔ s' a) a-subMemL s' a := by
  rw [relEqSub2, subMemL, subMemL]; ring
/-- 证明(s a) (s' a)可积 -/
theorem AntiAnti.intgGtRel (h:AntiAnti s) (h':AntiAnti s'):Integrable fun a => rel (s a) (s' a) := by
  simp only [relEqSubMem4 s s']
  exact h.intgSubMem.sub (h.degLeN h').intgSubMem
/-- 把积分化为差 -/
theorem AntiAnti.relEqSubMem (h:AntiAnti s) (h':AntiAnti s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMemL s a) - ∫ a, subMemL (fun a => s a ⊓ s' a) a := by
  simp only [relEqSubMem4 s s']
  exact integral_sub h.intgSubMem (h.degLeN h').intgSubMem
/-- 把积分化为差 -/
theorem AntiAnti.relEqSubMem2 (h:AntiAnti s) (h':AntiAnti s') :
    ∫ a, rel (s a) (s' a) = (∫ a, subMemL (fun a => s a ⊔ s' a) a) - ∫ a, subMemL s' a := by
  simp only [relEqSubMem3 s s']
  exact integral_sub (h.smEqTop h').intgSubMem h'.intgSubMem
/-- 化简证(0:L2F L) 0满足LowS -/
theorem antiA:LowS (0:L2F L) 0 :=
  ⟨fun a ha => constEqTop2 (by simpa using ha), fun _ ha => constEqBot3 ha⟩
/-- 改写证积分为零 -/
theorem subMemEqZero4: ∫ a, subMemL (0:L2F L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [subMemL, stepEqBot, ite_eq_left h.le, ite_eq_left h, totalRank, sub_self, Pi.zero_apply]
  · rw [subMemL, stepEqBot, ite_eq_right h.not_ge, ite_eq_right h.not_gt, CRL.val_bot, sub_self, Pi.zero_apply]
/-- 推出x.mom1=∫ a,subMemL x.step a -/
theorem AntiAnti.addEqRange (h:AntiAnti x.step):x.mom1 = ∫ a, subMemL x.step a := by
  have h₀:AntiAnti (0:L2F L).step := antiA.ofapplyA
  have int:Integrable (fun p:ℝ × ℝ => p.1-p.2) (rankMeas x 0) := (integrableGt_2 x 0).sub (intgGtMes2 x 0)
  have pos := maxEqRel x 0
  have neg := maxEqRel 0 x
  rw [mesId8 x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.relEqSubMem h,
    subMemEqZero4] at neg
  rw [h.relEqSubMem h₀] at pos
  have diff: ∫ p, (max (p.1-p.2) 0-max (-(p.1-p.2)) 0) ∂rankMeas x 0 = x.mom1 := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrableGt_2 x 0) (intgGtMes2 x 0), ← mes7, ← mes6, valEqZero6, sub_zero]
  have isIntIff:Integrable (fun p:ℝ × ℝ => max (-(p.1-p.2)) 0) (rankMeas x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part isIntIff, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0:L2F L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith
/-- 由iocBd4推得intOnIoi -/
theorem AntiAnti.intOnIoi (hx:AntiAnti x.step) (hy:AntiAnti y.step):IntegrableOn (integratedRank x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.filterLePow
  obtain ⟨R', hR', optionEquivLeftNeAeval, hAnti⟩ := hy.filterLePow
  have wxA:LowS x (R+R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have wyA:LowS y (R+R') := ⟨fun a ha => optionEquivLeftNeAeval a (by linarith), fun a ha => hAnti a (by linarith)⟩
  have anti:Antitone (integratedRank x y) := fun r r' e =>
    integral_mono (hx.intgGtRel (hy.midFldGt r')) (hx.intgGtRel (hy.midFldGt r)) fun a =>
      relBd _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2*(R+R'))).indicator fun _ => 2*(R+R')*totalRank L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (valNonneg34 x y r)]
  refine iocBd4 wxA wyA (fun a => ?_) hr
  rw [rel]
  linarith [CRL.leTopNonnegLe (x.step a), CRL.padicNonneg (x.step a ⊓ y.step a)]
/-- 反证证b换成a不改变阶梯值 -/
theorem step51 (hx:(range x.step).Finite): ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti:Antitone fun a => val (x.step a) := fun a b e => RLat.strictMonotoneLe (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont:ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin:((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e:val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact aEqB3 (x.anti h) e.ge
  · exact (aEqB3 (x.anti h) e.le).symm
/-- 验证条件集满足Dense -/
theorem dnsRange:Dense {y:L2F L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := rangeStrictBd x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩
/-- 推出(range (x.shift c).step).Finite -/
theorem rangeAbs (hx:(range x.step).Finite) (c:ℝ):(range (x.shift c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a-c))
/-- 由stepEqBot推得rangeStep2 -/
theorem rangeStep2:(range (0:L2F L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [stepEqBot]; split_ifs <;> simp)
/-- 改写得(range (t•x).step).Finite -/
theorem rangeStep3 (hx:(range x.step).Finite) (t:ℝ≥0):(range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3]; exact rangeStep2
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a/t, (stepBd ht x a).symm⟩)
/-- 验证阶梯滤过的Isometry -/
theorem isoGtAbs (c:ℝ):Isometry fun x:L2F L => x.shift c :=
  Isometry.of_dist_eq fun x y => dist17 x y c
/-- 逐点证mom1连续 -/
theorem cont7:Continuous (mom1:L2F L → ℝ) := by
  have e:(mom1:L2F L → ℝ) = fun x => cPair (const 1) x := funext fun x => by rw [matEqMul, one_mul]
  rw [e]
  unfold cPair radius
  fun_prop
/-- 改写证negShift为零 -/
theorem valEqZero42:(0:L2F L).negShift = 0 := by rw [negShift, valEqZero6, neg_zero, natAbsEqX]
/-- 推出(t•x).negShift=t•x.negShift -/
theorem eqNeSimpEq (t:ℝ≥0) (x:L2F L):(t • x).negShift = t • x.negShift := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, RMA.valEqZero3, valEqZero42]
  · apply APF.L2F.ext; funext a
    rw [negShift, negShift, natAbsEqStep, stepBd ht, stepBd ht, natAbsEqStep, mul2]
    congr 1
    field_simp
end L2F
end APF
end
end

/- P.M23182 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA RLat L2F
/-- 推出ν.real D≤μ.real (⋂ n,C n) -/
theorem realBd6 {X:Type*} [MeasurableSpace X] {μ ν:Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C:ℕ → Set X} (anti:Antitone C) (measGt: ∀ n, MeasurableSet (C n)) {D:Set X}
    (h: ∀ n, ν.real D ≤ μ.real (C n)):ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measGt n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h
/-- 改写得μ.real (⋃ j,A j)≤c -/
theorem realLeC {X J:Type*} [MeasurableSpace X] [Countable J] {μ:Measure X}
    [IsFiniteMeasure μ] {A:J → Set X} {c:ℝ} (h: ∀ s:Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono:Monotone fun s:Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h
/-- 反证得μ=ν -/
theorem posOnePosNatEq {μ ν:Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst:μ.map Prod.fst = ν.map Prod.fst) (snd:μ.map Prod.snd = ν.map Prod.snd)
    (hi: ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs: ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')):μ = ν := by
  refine genSpaceEq fun c c' => ?_
  let ε:ℕ → ℝ := fun n => 1/(n+1)
  have pos: ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti: ∀ a, Antitone fun n => Ici (a-ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub: ∀ a n, Ici a ⊆ Ioi (a-ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small: ∀ {a a' b b':ℝ}, b < a → b' < a' → ∃ n, b < a-ε n ∧ b' < a'-ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim: ∀ {a b:ℝ}, (∀ n, a-ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter:ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (realBd6 (C := fun n => Ici (c-ε n) ×ˢ Ici (c'-ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union:ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (realBd6 (C := fun n => Ici (c-ε n) ×ˢ univ ∪ univ ×ˢ Ici (c'-ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have cNePow: ∀ (ρ:Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')+ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c)+(ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := cNePow μ
  have h₂ := cNePow ν
  rw [fst, snd] at h₁
  linarith
/-- 要求组合bot与top等条件 -/
structure SublatBotTopIciData {L:Type*} [CRL L] (𝒜 ℬ:Sublattice L):Prop where
  bot: ⊥ ∈ 𝒜
  top: ⊤ ∈ 𝒜
  bot': ⊥ ∈ ℬ
  top': ⊤ ∈ ℬ
  mul: ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U*val V
namespace SublatBotTopIciData
variable {L:Type*} [CRL L] {𝒜 ℬ:Sublattice L} (h:SublatBotTopIciData 𝒜 ℬ)
include h
/-- 推出(U⊔U')⊓V≤U⊓V⊔U'⊓V -/
theorem supLeInfLeInfRightLe {U U' V:L} (hU:U ∈ 𝒜) (hU':U' ∈ 𝒜) (hV:V ∈ ℬ):(U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (aEqB3 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (val_sup_add_val_inf U U')]
  exact le_of_eq (by ring)
variable {y y' z z':L2F L} (hy: ∀ a, y.step a ∈ 𝒜) (hz: ∀ a, z.step a ∈ ℬ)
include hy hz
/-- 将rankMeas化为积 -/
theorem prod14:rankMeas y z = y.rankMes.prod z.rankMes :=
  mesE y z fun a b => by rw [measureReal_prod_prod, rankstep, rankstep, h.mul _ (hy a) _ (hz b)]
variable (hy': ∀ a, y'.step a ∈ 𝒜) (hz': ∀ a, z'.step a ∈ ℬ)
include hy' hz'
/-- 用rel控制real -/
theorem prodLeRel {J:Type*} (s:Finset J) {U V:J → L} {A B:J → Set (ℝ × ℝ)} (hU: ∀ j, DepTauDep y y' (U j) (A j))
    (hV: ∀ j, DepTauDep z z' (V j) (B j)) {W:L} (hW: ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ mvP274 transLeExpLeExpLe:L}
    {A₀ Bp matA20:Set (ℝ × ℝ)} (h₀:DepTauDep y y' U₀ A₀) (hp:DepTauDep z z' mvP274 Bp) (hm:DepTauDep z z' transLeExpLeExpLe matA20)
    (monic36:U₀ ⊓ mvP274 ≤ W) :
    ((rankMeas y y').prod (rankMeas z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (Bp \ matA20)) ≤
      rel (W ⊓ mvP274) transLeExpLeExpLe := by
  classical
  have isAlgAux2: ∀ {U A}, DepTauDep y y' U A → U ∈ 𝒜 := fun k => k.zModIff h.bot h.top hy hy'
  have hBotE: ∀ {V B}, DepTauDep z z' V B → V ∈ ℬ := fun k => k.zModIff h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ mvP274 transLeExpLeExpLe A₀ Bp matA20 with
  | empty =>
    refine le_trans (le_of_eq ?_) (relBd3 (le_inf monic36 inf_le_right) transLeExpLeExpLe)
    have split := measureReal_inter_add_sdiff (μ := rankMeas z z') (s := Bp) hm.msSet10 (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (isAlgAux2 h₀) _ (hBotE hp), h.mul _ (isAlgAux2 h₀) _ (hBotE (hp.degLeN hm)), h₀.evalEqC,
      hp.evalEqC, (hp.degLeN hm).evalEqC, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW': ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.smEqTop (hU j)) (hp.degLeN (hV j)) hm
      ((h.supLeInfLeInfRightLe (isAlgAux2 h₀) (isAlgAux2 (hU j)) (hBotE (hp.degLeN (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans monic36)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have htOneVal9 := ih hW' h₀ hp (hm.smEqTop (hV j)) monic36
    have fromColsBound := addBd41 (W ⊓ mvP274) transLeExpLeExpLe (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside htOneVal9).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (mvP274 ⊓ V j) ⊓ transLeExpLeExpLe = W ⊓ mvP274 ⊓ (transLeExpLeExpLe ⊓ V j) by ac_rfl, ← inf_assoc W mvP274 (V j)]
      linarith
/-- 用val W控制real -/
theorem prodBd17 {J:Type*} [Countable J] (p q:J → DepDist) {W:L}
    (hW: ∀ j, distBd6 y y' (p j) ⊓ distBd6 z z' (q j) ≤ W) :
    ((rankMeas y y').prod (rankMeas z z')).real (⋃ j, distBd4 (p j) ×ˢ distBd4 (q j)) ≤ val W :=
  realLeC fun s => by
    have := h.prodLeRel hy hz hy' hz' s (fun j => .distBd144 (p j)) (fun j => .distBd144 (q j)) (fun j _ => hW j)
      .numEqOne .top .numEqOne (inf_le_left.trans bot_le)
    simpa [rel, CRL.val_bot] using this
/-- 用val控制real -/
theorem prodLeStep (c c':ℝ) :
    ((rankMeas y y').prod (rankMeas z z')).real ((fun r => r.1+r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((APF.RMA.box y z).step c ⊓ (APF.RMA.box y' z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prodBd17 hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1:ℝ):WithBot ℝ), ((a.2:ℝ):WithBot ℝ)))
    (fun a => (((c-a.1:ℝ):WithBot ℝ), ((c'-a.2:ℝ):WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1+r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2+r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [distBd4, ici5, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [distBd6, step49]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using stepBd3 y z a.1 (c-a.1))
      (by simpa using stepBd3 y' z' a.2 (c'-a.2))
/-- 分情形时用val控制real -/
theorem prodLeStep2 (c c':ℝ) :
    ((rankMeas y y').prod (rankMeas z z')).real ((fun r => r.1+r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((APF.RMA.box y z).step c ⊔ (APF.RMA.box y' z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prodBd17 hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a:ℝ):WithBot ℝ), ⊥)) fun a => (⊥, ((a:ℝ):WithBot ℝ)))
    (Sum.elim (fun a => (((c-a:ℝ):WithBot ℝ), ⊥)) fun a => (⊥, ((c'-a:ℝ):WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1+r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, distBd4, ici5, botEqUniv, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2+r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, distBd4, ici5, botEqUniv, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [distBd6] using stepBd3 y z a (c-a))
    · exact le_sup_of_le_right (by simpa [distBd6] using stepBd3 y' z' a (c'-a))
/-- 将rankMeas化为和 -/
theorem prod7:rankMeas (APF.RMA.box y z) (APF.RMA.box y' z') = ((rankMeas y y').prod (rankMeas z z')).map fun r => r.1+r.2 := by
  have add:Measurable fun r:(ℝ × ℝ) × ℝ × ℝ => r.1+r.2 := measurable_add
  refine posOnePosNatEq ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [mapMes, mes9, h.prod14 hy hz, ← mapMes y y', ← mapMes z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [mapsndMes, mes9, h.prod14 hy' hz', ← mapsndMes y y', ← mapsndMes z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), jointIci]
    exact h.prodLeStep hy hz hy' hz' c c'
  · have shape := ((DepTauDep.distBd144 (x := (APF.RMA.box y z)) (y := (APF.RMA.box y' z')) (c, ⊥)).smEqTop (.distBd144 (⊥, c'))).evalEqC
    simp only [distBd6, distBd4, step49, botEqTop, inf_top_eq, top_inf_eq, ici5, botEqUniv] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.prodLeStep2 hy hz hy' hz' c c'
/-- 环化简，把幂化为和 -/
theorem dist29 (hm:totalRank L = 1) (h0:y.mom1 = y'.mom1) :
    dist (APF.RMA.box y z) (APF.RMA.box y' z')^2 = dist y y'^2+dist z z'^2 := by
  have arithmeticOrder: ∀ x x':L2F L, IsProbabilityMeasure (rankMeas x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [mesId5, hm])
  have mem: ∀ x x':L2F L, MemLp (fun p:ℝ × ℝ => p.1-p.2) 2 (rankMeas x x') := fun x x' =>
    (memGtMes x x').sub (memGtMes2 x x')
  have zero: ∫ p, (p.1-p.2) ∂rankMeas y y' = 0 := by
    rw [integral_sub (integrableGt_2 y y') (intgGtMes2 y y'), ← mes7, ← mes6, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (rankMeas z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (rankMeas y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [distsub, distsub, distsub, h.prod7 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1-r.1.2)^2+(r.2.1-r.2.2)^2+2*((r.1.1-r.1.2)*(r.2.1-r.2.2)))
        ∂(rankMeas y y').prod (rankMeas z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p:ℝ × ℝ => p.1-p.2) fun p:ℝ × ℝ => p.1-p.2, zero,
        integral_fun_fst fun p:ℝ × ℝ => (p.1-p.2)^2, integral_fun_snd fun p:ℝ × ℝ => (p.1-p.2)^2]
      simp
end SublatBotTopIciData
end APF
end
end

/- P.M78396 -/
section
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace APF.FlatR.BotSupEqIic
section real
variable {f:ℝ → ℝ} {a:ℝ}
/-- 把积分化为差 -/
theorem exp130 (a p q:ℝ) :
    ∫ β in p..q, a*Real.exp (a*β) = Real.exp (a*q)-Real.exp (a*p) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun β => Real.exp (a*β)) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp
/-- 验证intervalGtExp2 -/
theorem intervalGtExp2 (hf:Antitone f) (a p q:ℝ) :
    IntervalIntegrable (fun β => a*Real.exp (a*β)*f β) volume p q :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)
/-- 用积分控制积 -/
theorem expBd119 (hf:Antitone f) (ha:0 < a) {p q:ℝ} (h:p ≤ q) :
    (Real.exp (a*q)-Real.exp (a*p))*f q ≤ ∫ β in p..q, a*Real.exp (a*β)*f β := by
  rw [← exp130, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalGtExp2 hf a p q) fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ.2) (by positivity)
/-- 用积控制积分 -/
theorem expBd128 (hf:Antitone f) (ha:0 < a) {p q:ℝ} (h:p ≤ q) :
    ∫ β in p..q, a*Real.exp (a*β)*f β ≤ (Real.exp (a*q)-Real.exp (a*p))*f p := by
  rw [← exp130, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (intervalGtExp2 hf a p q)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ.1) (by positivity)
/-- 用积分控制Real.exp (a*q)*f q -/
theorem expLeIic (hf:Antitone f) (ha:0 < a) (hi:Integrable fun β => a*Real.exp (a*β)*f β)
    (q:ℝ):Real.exp (a*q)*f q ≤ ∫ β in Iic q, a*Real.exp (a*β)*f β := by
  have e: ∫ β in Iic q, a*Real.exp (a*β)*f q = Real.exp (a*q)*f q := by
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Iic ha]
    field_simp
  rw [← e]
  refine setIntegral_mono_on (((integrableOn_exp_mul_Iic ha q).const_mul a).mul_const _) hi.integrableOn
    measurableSet_Iic fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ) (by positivity)
end real
variable {M:CMS.{0} ℚ} {σ:Type} [Fintype σ]
/-- 要求SubBotLeInt含bot_le及mono -/
structure SubBotLeInt (K:M.toSMS.Sub σ) (S:ℝ → ℝ → M.toSMS.Sub σ) (P:ℝ → M.toSMS.Sub σ) (f:ℝ → ℝ):Prop where
  bot_le: ∀ β c, K ≤ S β c
  mono: ∀ {β β' c c'}, β' ≤ β → c ≤ c' → S β c ≤ S β' c'
  monotone34:Monotone P
  le: ∀ β c, S β c ≤ P c
  anti:Antitone f
  nonneg: ∀ β, 0 ≤ f β
  rel: ∀ β c, M.rel (S β c) K = ENNReal.ofReal (Real.exp c*f β)
  pure: ∀ β {c c'}, c' ≤ c → M.rel (S β c) (P c') = ENNReal.ofReal ((Real.exp c-Real.exp c')*f β)
namespace SubBotLeInt
variable {K:M.toSMS.Sub σ} {S:ℝ → ℝ → M.toSMS.Sub σ} {P:ℝ → M.toSMS.Sub σ} {f:ℝ → ℝ} (h:SubBotLeInt K S P f)
  {a:ℝ}
include h
/-- 环化简，把M.rel化为指数 -/
theorem relEqReal40 (β:ℝ) {c c':ℝ} (hc:c' ≤ c) :
    M.rel (S β c) (S β c') = ENNReal.ofReal ((Real.exp c-Real.exp c')*f β) := by
  have e := M.rel_add (h.bot_le β c') (h.mono (le_refl β) hc)
  have h₀ := h.nonneg β
  have h₁:0 ≤ Real.exp c-Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
  rw [h.rel, h.rel, show Real.exp c*f β = (Real.exp c-Real.exp c')*f β+Real.exp c'*f β by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at e
  exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e).symm
/-- 双向比较，将M.rel化为和 -/
theorem relEqReal16 {T:M.toSMS.Sub σ} {β β' c c':ℝ} (hβ:β' ≤ β) (hc:c' ≤ c) (h₁:S β' c' ≤ T)
    (h₂:T ≤ P c') :
    M.rel (T ⊔ S β c) K = ENNReal.ofReal ((Real.exp c-Real.exp c')*f β)+M.rel T K := by
  rw [M.rel_add ((h.bot_le _ _).trans h₁) le_sup_left, M.rel7]
  congr 1
  exact le_antisymm ((M.relBd _ ((h.mono hβ le_rfl).trans h₁)).trans (h.relEqReal40 β hc).le)
    ((h.pure β hc).ge.trans (M.relBd _ h₂))
/-- 选取T给出T的下界 -/
theorem addLeReal (ha:0 < a) {V:M.toSMS.Sub σ} (hV: ∀ β, S β (a*β) ≤ V) (p:ℝ) {δ:ℝ} (hδ:0 ≤ δ)
    (n:ℕ): ∃ T, S (p+n*δ-δ) (a*(p+n*δ-δ)) ≤ T ∧ T ≤ P (a*(p+n*δ-δ)) ∧ T ≤ V ∧
      ENNReal.ofReal (Real.exp (-(a*δ)) * ∫ β in p..p+n*δ, a*Real.exp (a*β)*f β) ≤ M.rel T K := by
  induction n with
  | zero => exact ⟨_, le_rfl, h.le _ _, hV _, by simp⟩
  | succ n ih =>
    obtain ⟨T, h₁, h₂, h₃, h₄⟩ := ih
    set q := p+n*δ with hq
    have e:p+(n+1:ℕ)*δ = q+δ := by push_cast; ring
    have hc:a*(q-δ) ≤ a*q := mul_le_mul_of_nonneg_left (sub_le_self _ hδ) ha.le
    rw [e, add_sub_cancel_right]
    refine ⟨T ⊔ S q (a*q), le_sup_right, sup_le (h₂.trans (h.monotone34 hc)) (h.le _ _), sup_le h₃ (hV _), ?_⟩
    rw [h.relEqReal16 (sub_le_self _ hδ) hc h₁ h₂, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalGtExp2 h.anti a p q) (intervalGtExp2 h.anti a q (q+δ)), mul_add, add_comm]
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) h₄)
    refine (mul_le_mul_of_nonneg_left (expBd128 h.anti ha (le_add_of_nonneg_right hδ))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
/-- 用v控制指数 -/
theorem tailLeReal {V:M.toSMS.Sub σ} (ha:0 < a) (hV: ∀ β, S β (a*β) ≤ V) {v:ℝ} (hvAux:0 ≤ v)
    (hrel:M.rel V K = ENNReal.ofReal v) {p q:ℝ} (hpq:p ≤ q) :
    ∫ β in p..q, a*Real.exp (a*β)*f β ≤ v := by
  have lim:Tendsto (fun n:ℕ => Real.exp (-(a*((q-p)/n))) * ∫ β in p..q, a*Real.exp (a*β)*f β)
      atTop (𝓝 (Real.exp (-(a*0)) * ∫ β in p..q, a*Real.exp (a*β)*f β)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (q-p)).const_mul a).neg.rexp.mul_const _
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at lim
  refine le_of_tendsto lim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn':(0:ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨T, -, -, h₃, h₄⟩ := h.addLeReal ha hV p (div_nonneg (sub_nonneg.2 hpq) hn'.le) n
  rw [mul_div_cancel₀ _ hn'.ne', add_sub_cancel] at h₄
  exact (ENNReal.ofReal_le_ofReal_iff hvAux).1 (hrel ▸ h₄.trans (M.relBd3 h₃ K))
/-- 化简合并积与积分的条件 -/
theorem intgLeV {V:M.toSMS.Sub σ} (ha:0 < a) (hV: ∀ β, S β (a*β) ≤ V) {v:ℝ} (hvAux:0 ≤ v)
    (hrel:M.rel V K = ENNReal.ofReal v):(Integrable fun β => a*Real.exp (a*β)*f β) ∧
      ∫ β, a*Real.exp (a*β)*f β ≤ v := by
  have pos: ∀ β, 0 ≤ a*Real.exp (a*β)*f β := fun β => mul_nonneg (by positivity) (h.nonneg β)
  have bound: ∀ᶠ R:ℝ in atTop, ∫ β in -R..R, a*Real.exp (a*β)*f β ≤ v :=
    (eventually_ge_atTop 0).mono fun R hR => h.tailLeReal ha hV hvAux hrel (by linarith)
  have hi:Integrable fun β => a*Real.exp (a*β)*f β := by
    refine integrable_of_intervalIntegral_norm_bounded v (fun R:ℝ => (intervalGtExp2 h.anti a (-R) R).1)
      tendsto_neg_atTop_atBot tendsto_id ?_
    simpa only [Real.norm_of_nonneg (pos _), id] using bound
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) bound⟩
/-- 用指数控制M.rel -/
theorem relLeReal11 (ha:0 < a) (hi:Integrable fun β => a*Real.exp (a*β)*f β) (B:Finset ℝ) :
    ∀ b, (∀ β ∈ B, β ≤ b) → M.rel ((B.sup fun β => S β (a*β)) ⊔ S b (a*b)) K ≤
      ENNReal.ofReal (∫ β in Iic b, a*Real.exp (a*β)*f β) := by
  have pos: ∀ β, 0 ≤ a*Real.exp (a*β)*f β := fun β => mul_nonneg (by positivity) (h.nonneg β)
  induction B using Finset.induction_on_max with
  | empty =>
    intro b _
    rw [Finset.sup_empty, bot_sup_eq, h.rel]
    exact ENNReal.ofReal_le_ofReal (expLeIic h.anti ha hi b)
  | insert b' B hB ih =>
    intro b hb
    have hb':b' ≤ b := hb b' (Finset.mem_insert_self _ _)
    have low:(B.sup fun β => S β (a*β)) ⊔ S b' (a*b') ≤ P (a*b') :=
      sup_le (Finset.sup_le fun β hβ => (h.le _ _).trans
        (h.monotone34 (mul_le_mul_of_nonneg_left (hB β hβ).le ha.le))) (h.le _ _)
    rw [Finset.sup_insert, sup_comm (S b' _), h.relEqReal16 hb' (mul_le_mul_of_nonneg_left hb' ha.le) le_sup_right low,
      ← sub_add_cancel (∫ β in Iic b, a*Real.exp (a*β)*f β) (∫ β in Iic b', a*Real.exp (a*β)*f β),
      intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg hb' fun β _ => pos β) (integral_nonneg pos)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (expBd119 h.anti ha hb')) (ih b' fun β hβ => (hB β hβ).le)
/-- 用指数控制M.rel -/
theorem relLeReal (ha:0 < a) (hi:Integrable fun β => a*Real.exp (a*β)*f β) (B:Finset ℝ) :
    M.rel ((B.sup fun β => S β (a*β)) ⊔ K) K ≤ ENNReal.ofReal (∫ β, a*Real.exp (a*β)*f β) := by
  obtain ⟨b, hb⟩ := B.bddAbove
  refine (M.relBd3 (sup_le_sup_left (h.bot_le b (a*b)) _) K).trans
    ((h.relLeReal11 ha hi B b hb).trans (ENNReal.ofReal_le_ofReal ?_))
  exact setIntegral_le_integral hi (.of_forall fun β => mul_nonneg (by positivity) (h.nonneg β))
/-- 由add_comm推得bogomolovEqAr -/
theorem bogomolovEqAr {V:M.toSMS.Sub σ} (ha:0 < a) (hV: ∀ β, S β (a*β) ≤ V) {v:ℝ} (hvAux:0 ≤ v)
    (hrel:M.rel V K = ENNReal.ofReal v)
    (span: ∀ ε > (0:ℝ≥0∞), ∃ B:Finset ℝ, M.rel V ((B.sup fun β => S β (a*β)) ⊔ K) ≤ ε) :
    (Integrable fun β => a*Real.exp (a*β)*f β) ∧ v = ∫ β, a*Real.exp (a*β)*f β := by
  obtain ⟨hi, hle⟩ := h.intgLeV ha hV hvAux hrel
  refine ⟨hi, le_antisymm ?_ hle⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun β => mul_nonneg (by positivity) (h.nonneg β)), ← hrel]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
  rw [add_comm]
  exact (M.relBd2 _ _ _).trans (add_le_add hB (h.relLeReal ha hi B))
end SubBotLeInt
end APF.FlatR.BotSupEqIic
end
end

/- P.M37078 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA FMS SMS SMS.Sub
variable {R:Type} [CommRing R] {M:FMS.{0} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 将rank化为积 -/
theorem subEqCard2 (X:M.Sub Unit):rank (M := M) (X.pow ι) = Fintype.card ι*rank X := by
  rw [rank, ← subEqBot8 (ι := ι), M.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]
/-- 改写证证rank对交次可加 -/
theorem comapInfLeInfLeft (X:M.Sub Unit) (t:Matrix κ ι R) (A:M.Sub ι) :
    rank (M := M) (A ⊓ X.pow ι) ≤ rank (M := M) (A ⊓ comap t ⊥ ⊓ X.pow ι)+rank (M := M) (A.map t ⊓ X.pow κ) := by
  have h:rank (M := M) ((A ⊓ X.pow ι).map t) ≤ rank (M := M) (A.map t ⊓ X.pow κ) :=
    powSucc ((leInfInfLeLeftLe t _ _).trans (inf_le_inf_left _ (arMemLe t X)))
  rw [rankMapKer t, inf_right_comm]
  linarith
/-- 改写证环化简证rank保持加法 -/
theorem comapEqSub2 (t:Matrix κ ι R) (B:M.Sub κ) :
    rank (M := M) (⊤ : M.Sub ι)+rank (M := M) (B ⊓ map t ⊤) = rank (M := M) (B.comap t)+rank (M := M) (map t ⊤) := by
  rw [rankMapKer t (B.comap t), rankMapKer t ⊤, comapEqSub, ← comapSmId3, inf_bot_eq, top_inf_eq, inf_comm B]
  ring
/-- 线性组合估计和的上界 -/
theorem comapLeInf (X:M.Sub Unit) (t:Matrix κ ι R) (B:M.Sub κ) :
    rank (M := M) (⊤ ⊓ X.pow ι)+rank (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      rank (M := M) (B.comap t ⊓ X.pow ι)+rank (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le:(X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (monoE t le_top) (arMemLe t X)
  have h₁ := RLat.subLeAdd (L := M.Sub κ) B le
  have h₂ := rankMapKer (M := M) t (X.pow ι)
  have h₃ := rankMapKer (M := M) t (X.pow ι ⊓ B.comap t)
  rw [comapSm2, inf_assoc, ← comapSmId3, inf_bot_eq, inf_comm _ B] at h₃
  simp only [subCardEq] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.comap t)]
  linarith
/-- 用差定义stepSub3 -/
def stepSub3 (x:M.F) (S:M.Sub ι) (a:ℝ):ℝ :=
  rank (M := M) (S ⊓ (x.step a).pow ι)-if a ≤ 0 then rank S else 0
/-- 用积分定义stepSub -/
def stepSub (x:M.F) (S:M.Sub ι):ℝ := ∫ a, stepSub3 x S a
/-- 把stepSub x S化为cPair -/
theorem mat250 (x:M.F) (S:M.Sub Unit):stepSub x S = cPair (L2F.ofLatEl S) x := by
  simp only [stepSub, stepSub3, nId, L2F.stepE3, subCardEq]
/-- 逐点得stepSub3 x S=0 -/
theorem stepEqZero [IsEmpty ι] (x:M.F) (S:M.Sub ι):stepSub3 x S = 0 := by
  funext a
  simp [stepSub3, sId2 S ⊥, FMS.rank_bot]
section Power
variable (M ι) [Nonempty ι]
/-- 化简证逆元非零 -/
theorem cardNeZero9:(Fintype.card ι:ℝ≥0)⁻¹ ≠ 0 := by simp
/-- 取素幂滤过中的Sub -/
abbrev TendstoNeCarrier:Type := (M.tendstoNe _ (cardNeZero9 ι)).Sub ι
variable {M ι}
/-- 取subCard2为S -/
def subCard2 (S:M.Sub ι):TendstoNeCarrier M ι := S
/-- 将val化为商 -/
theorem subCardEqCard (S:M.Sub ι):val (subCard2 S) = rank S/Fintype.card ι := by
  change ((((Fintype.card ι:ℝ≥0)⁻¹:ℝ≥0):ENNReal)*M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, rank, div_eq_inv_mul]
  simp
variable (ι)
/-- 组合Sub数据得到sub147 -/
def sub147:M.Sub Unit →o TendstoNeCarrier M ι := ⟨fun U => U.pow ι, fun _ _ h => spanBd2 h⟩
/-- 化简得val (sub147 ι U)=val U -/
theorem cardLeftEq (U:M.Sub Unit):val (sub147 ι U) = val U := by
  have:(Fintype.card ι:ℝ) ≠ 0 := by simp
  rw [subCardEq U, ← mul_div_cancel_left₀ (rank U) this, ← subEqCard2, ← subCardEqCard]
  rfl
/-- 素幂滤过中sub147为顶元 -/
theorem subEqTop18:sub147 ι (⊤ : M.Sub Unit) = ⊤ := subEqTop3
/-- 由L2F.mapRank构造sub49 -/
def sub49 (x:M.F):L2F (TendstoNeCarrier M ι) := L2F.mapRank (sub147 ι) (cardLeftEq ι) (subEqTop18 ι) x
/-- 将dist值化为dist x y -/
theorem dist133 (x y:M.F):dist (sub49 ι x) (sub49 ι y) = dist x y :=
  L2F.dist30 _ _ _ (fun U V => subSmEq U V) x y
/-- 推出radius (sub49 ι x)=radius x -/
theorem matMatEq5 (x:M.F):radius (sub49 ι x) = radius x := (L2F.mat18 _ _ _ x x).2
/-- 按定义证sub49与box换序 -/
theorem lawCardEq (x y:M.F):sub49 ι (APF.RMA.box x y) = (APF.RMA.box (sub49 ι x) (sub49 ι y)) :=
  L2F.distIdEq _ _ _ x y (by
    rw [cPair, cPair, ← matMatEq5 ι x, ← matMatEq5 ι y, ← dist133 ι x y]; rfl)
variable {ι}
/-- 将stepSub3化为积 -/
theorem stepSubEqCard (x:M.F) (S:M.Sub ι) (a:ℝ):stepSub3 x S a = Fintype.card ι *
    (val (subCard2 S ⊓ (sub49 ι x).step a)-if a ≤ 0 then val (subCard2 S) else 0) := by
  have:(Fintype.card ι:ℝ) ≠ 0 := by simp
  have e:val (subCard2 S ⊓ (sub49 ι x).step a) = rank (M := M) (S ⊓ (x.step a).pow ι)/Fintype.card ι :=
    subCardEqCard (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, subCardEqCard, stepSub3, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
/-- 将stepSub化为积 -/
theorem card72 (x:M.F) (S:M.Sub ι):stepSub x S = Fintype.card ι*cPair (L2F.ofLatEl (subCard2 S)) (sub49 ι x) := by
  simp only [stepSub, stepSubEqCard, integral_const_mul, L2F.stepE3]
end Power
/-- 逐点证stepSub3 x S可积 -/
theorem intgStepSub (x:M.F) (S:M.Sub ι):Integrable (stepSub3 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [stepEqZero]; exact integrable_zero _ _ _
  · exact funext (stepSubEqCard x S) ▸ (L2F.intgGtStep _ _).const_mul _
/-- 分情形时用stepSub控制和 -/
theorem addBd190 (x y:M.F) (S:M.Sub ι):stepSub x S+stepSub y S ≤ stepSub (APF.RMA.box x y) S := by
  cases isEmpty_or_nonempty ι
  · simp [stepSub, stepEqZero]
  · rw [card72, card72, card72, lawCardEq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (matBd _ _ _) (Nat.cast_nonneg _)
/-- 选取C控制stepSub x S -/
theorem mulNonneg (S:M.Sub ι): ∃ C, 0 ≤ C ∧ ∀ x:M.F, stepSub x S ≤ C*radius x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [stepSub, stepEqZero]⟩
  · refine ⟨Fintype.card ι*radius (L2F.ofLatEl (subCard2 S)), mul_nonneg (Nat.cast_nonneg _) (valNN _),
      fun x => ?_⟩
    rw [card72, mul_assoc, ← matMatEq5 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (matLeMul _ _)) (Nat.cast_nonneg _)
/-- 清分母，将stepSub化为和 -/
theorem natAbs19 (U:M.Sub Unit) (c:ℝ) (S:M.Sub ι) :
    stepSub ((L2F.ofLatEl U).shift c) S = rank (M := M) (S ⊓ U.pow ι)+c*rank S := by
  cases isEmpty_or_nonempty ι
  · simp [stepSub, stepEqZero, sId2 S ⊥, FMS.rank_bot]
  · have:(Fintype.card ι:ℝ) ≠ 0 := by simp
    have e:sub49 ι ((L2F.ofLatEl U).shift c) = (L2F.ofLatEl (sub147 ι U)).shift c := by
      rw [← L2F.stepIteEq _ (cardLeftEq ι)  (subEqTop18 ι)]; rfl
    have e':val (subCard2 S ⊓ sub147 ι U) = rank (M := M) (S ⊓ U.pow ι)/Fintype.card ι :=
      subCardEqCard (M := M) (S ⊓ U.pow ι)
    rw [card72, e, L2F.matE26, L2F.mat29, L2F.matIdEq, e', subCardEqCard]
    field_simp
/-- 将stepSub的顶元值化为card -/
theorem subEqCard5 (x:M.F):stepSub x (⊤ : M.Sub ι) = Fintype.card ι*x.mom1 := by
  have e: ∀ a, stepSub3 x (⊤ : M.Sub ι) a = Fintype.card ι*stepSub3 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [stepSub3, top_inf_eq, subEqCard2, rankmass, Fintype.card_unit]
    split_ifs <;> ring
  rw [stepSub, funext e, integral_const_mul, ← stepSub, mat250, L2F.topEqConst, L2F.matEqMul, one_mul]
/-- 化简证stepSub为零 -/
theorem subEqZero17 (x:M.F):stepSub x (⊥ : M.Sub ι) = 0 := by simp [stepSub, stepSub3, FMS.rank_bot]
/-- 分类估计和的上界 -/
theorem intgAdd {ι₁ ι₂ ι₃ ι₄:Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x:M.F}
    {A:M.Sub ι₁} {B:M.Sub ι₂} {C:M.Sub ι₃} {D:M.Sub ι₄}
    (h: ∀ X:M.Sub Unit, rank (M := M) (A ⊓ X.pow _)+rank (M := M) (B ⊓ X.pow _) ≤
      rank (M := M) (C ⊓ X.pow _)+rank (M := M) (D ⊓ X.pow _)) (e:rank A+rank B = rank C+rank D) :
    stepSub x A+stepSub x B ≤ stepSub x C+stepSub x D := by
  rw [stepSub, stepSub, stepSub, stepSub, ← integral_add (intgStepSub _ _) (intgStepSub _ _),
    ← integral_add (intgStepSub _ _) (intgStepSub _ _)]
  refine integral_mono ((intgStepSub _ _).add (intgStepSub _ _))
    ((intgStepSub _ _).add (intgStepSub _ _)) fun a => ?_
  have := h (x.step a)
  simp only [stepSub3]
  split_ifs <;> linarith
/-- 化简估计和的上界 -/
theorem addBd281 (x:M.F) (A B:M.Sub ι):stepSub x A+stepSub x B ≤ stepSub x (A ⊔ B)+stepSub x (A ⊓ B) :=
  intgAdd (fun X => by
    simpa only [inf_comm (X.pow ι), subCardEq] using RLat.addBd41 (L := M.Sub ι) (X.pow ι) A B)
    (rankinf A B).symm
/-- 用和控制stepSub x A -/
theorem comapBd8 (x:M.F) (t:Matrix κ ι R) (A:M.Sub ι) :
    stepSub x A ≤ stepSub x (A ⊓ comap t ⊥ : M.Sub ι)+stepSub x (A.map t:M.Sub κ) := by
  have := intgAdd (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ comap t ⊥) (D := A.map t)
    (fun X => by simpa [FMS.rank_bot] using comapInfLeInfLeft X t A) (by rw [FMS.rank_bot, rankMapKer t A]; ring)
  rwa [subEqZero17, add_zero] at this
/-- 素幂滤过中和的上界 -/
theorem subLeSm (x:M.F) (t:Matrix κ ι R) (B:M.Sub κ):stepSub x (⊤ : M.Sub ι)+stepSub x (B ⊓ map t ⊤ : M.Sub κ) ≤
    stepSub x (B.comap t:M.Sub ι)+stepSub x (map t ⊤ : M.Sub κ) :=
  intgAdd (fun X => comapLeInf X t B) (comapEqSub2 t B)
/-- 对hS归纳得stepSub x S=0 -/
theorem valEqZero301 {𝒰:Set (M.Sub Unit)} {x:M.F} (hm:x.mom1 = 0)
    (le: ∀ (ι:Type) [Fintype ι] (S:M.Sub ι), GeneratedBy 𝒰 ι S → stepSub x S ≤ 0) (gen: ∀ U ∈ 𝒰, stepSub x U = 0)
    {S:M.Sub ι} (hS:GeneratedBy 𝒰 ι S):stepSub x S = 0 := by
  have top: ∀ (ι:Type) [Fintype ι], stepSub x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [subEqCard5, hm, mul_zero]
  have weierstrassPE: ∀ (ι:Type) [Fintype ι] (A B:M.Sub ι), GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → stepSub x A = 0 → stepSub x B = 0 →
      stepSub x (A ⊔ B) = 0 ∧ stepSub x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := addBd281 x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have evalNe: ∀ (ι κ:Type) [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι), GeneratedBy 𝒰 ι A → stepSub x A = 0 →
      stepSub x (A.map t:M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := comapBd8 x t A
    have h₂ := le _ _ (a.inf ((GeneratedBy.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact subEqZero17 x
  | inf a b ha hb => exact (weierstrassPE _ _ _ a b ha hb).2
  | sup a b ha hb => exact (weierstrassPE _ _ _ a b ha hb).1
  | map t a ha => exact evalNe _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := evalNe _ _ t ⊤ (.top ι) (top ι)
    have h₁ := subLeSm x t B
    have h₂ := (weierstrassPE _ _ _ b ((GeneratedBy.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith
/-- 线性组合得cPair x y=0 -/
theorem matEqZero56 {𝒰:Set (M.Sub Unit)} {x:M.F} (hm:x.mom1 = 0)
    (h: ∀ S, GeneratedBy 𝒰 Unit S → stepSub x S = 0) {y:M.F} (hy: ∀ a, y.step a ∈ M.genCl 𝒰 Unit):cPair x y = 0 := by
  have step: ∀ a, cPair (L2F.ofLatEl (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn:0 < radius x+1 := by linarith [valNN x]
    obtain ⟨S, hS, opTgt⟩ := hy a ((ε/(radius x+1))^2) (by positivity)
    have h₁ := matLeDist2 x (L2F.ofLatEl (y.step a)) (L2F.ofLatEl S)
    rw [matE x (L2F.ofLatEl S), ← mat250, h S hS, sub_zero, matE] at h₁
    rw [← L2F.dist19] at opTgt
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) opTgt)
    nlinarith [dist_nonneg (x := L2F.ofLatEl (y.step a)) (y := L2F.ofLatEl S)]
  simp [matE x, L2F.integrableEqStep y, step, hm]
end APF.ResGeo
end
end

/- P.M98153 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.ResGeo.CastNonneg
open RMA L2F
variable {L:Type*} [CRL L] {n n' x y:L2F L}
/-- 用外延性，把rankMes化为映射 -/
theorem mes31 (x y:L2F L):(x ⊓ y).rankMes = (rankMeas x y).map fun p => min p.1 p.2 :=
  mesIciEq _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step11, ← jointIci]
    congr 1
    ext p
    simp [Prod.le_def]
/-- 线性组合，把积分化为差 -/
theorem maxEqAbs (x y:L2F L) (r:ℝ) :
    ∫ p, max (p.2-p.1-r) 0 ∂rankMeas x y = y.mom1-(x.shift r ⊓ y).mom1 := by
  have int:Integrable (fun p:ℝ × ℝ => min (p.1+r) p.2) (rankMeas x y) :=
    ((integrableGt_2 x y).add (integrable_const r)).inf (intgGtMes2 x y)
  rw [mes6 x y, mom1, mes31, integral_map (by fun_prop) (by fun_prop), mes19,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (intgGtMes2 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith
/-- 双向比较，把mom1化为和 -/
theorem add454 (h:IsOpp n n') (hx:stepCan n n' x) (hy:stepCan n n' y) :
    ((APF.RMA.box x n) ⊓ (APF.RMA.box y n)).mom1 = (x ⊓ y).mom1+n.mom1 := by
  refine le_antisymm ?_ ?_
  · have le:(APF.RMA.box ((APF.RMA.box x n) ⊓ (APF.RMA.box y n)) n') ≤ x ⊓ y :=
      le_inf ((boxInc inf_le_left le_rfl).trans_eq (h.xId4 hx))
        ((boxInc inf_le_right le_rfl).trans_eq (h.xId4 hy))
    have := cardBd15 le
    rw [addE, h.eNNRealLeBall] at this
    linarith
  · rw [← addE]
    exact cardBd15 (le_inf (boxInc inf_le_left le_rfl) (boxInc inf_le_right le_rfl))
/-- 推出stepCan n n' (x.shift r) -/
theorem natAbs13 (hx:stepCan n n' x) (r:ℝ):stepCan n n' (x.shift r) := fun a => hx (a-r)
/-- 由mesIciEq2推得mes24 -/
theorem mes24 (h:IsOpp n n') (hx:stepCan n n' x) (hy:stepCan n n' y) :
    ((rankMeas (APF.RMA.box x n) (APF.RMA.box y n)).map fun q => q.1-q.2) = (rankMeas x y).map fun q => q.1-q.2 := by
  have int: ∀ u v:L2F L, Integrable (fun t => t) ((rankMeas u v).map fun q => q.1-q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrableGt_2 u v).sub (intgGtMes2 u v))
  have cut: ∀ (u v:L2F L) (r:ℝ), ∫ t, max (t-r) 0 ∂((rankMeas u v).map fun q => q.1-q.2) =
      u.mom1-(v.shift r ⊓ u).mom1 := fun u v r => by
    rw [← maxEqAbs, mesId8 v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine IntgIsMes.mesIciEq2 (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← natAbsE2, add454 h (natAbs13 hy r) hx, addE]
  ring
end APF.ResGeo.CastNonneg
end
end

/- Q.M76212 -/
section
namespace valSr
open Finset MulSec Filter Topology
open Classical
noncomputable section
/-- 归纳时用2^(6*k)控制基数 -/
lemma idealLePow2 (n m l k:ℕ) (mvPA:0 < k) (hk:m ≤ k*k):(#(idlInc n m l):ℝ) ≤ 2^(6*k) := by
  have k1A:(0:ℝ) < k := by exact_mod_cast mvPA
  have t: ∀ n:ℕ, (∏ r ∈ range n, (r+1+k:ℝ)^2/((r+1)*(r+1+2*k)))*(n+2*k).choose k =
      ((n+k).choose k*(2*k).choose k:ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      have a := Nat.choose_mul_succ_eq (n+k) k; have b := Nat.choose_mul_succ_eq (n+2*k) k
      rw [show n+k+1-k = n+1 by omega, Nat.add_right_comm] at a
      rw [show n+2*k+1-k = n+1+k by omega, Nat.add_right_comm] at b
      rify at a b
      rw [prod_range_succ]
      generalize Finset.prod (M := ℝ) (range n) _ = P at *
      field_simp
      linear_combination (n+1+k)*(n+1+2*k)*i-P*(n+1+k)*b +
        ((2*k).choose k)*(n+1+2*k)*a
  have t2:(∏ r ∈ range n, (r+1+k:ℝ)^2/((r+1)*(r+1+2*k))) ≤ 2^(2*k) :=
    le_of_mul_le_mul_right ((t n).trans_le (by
      rw [mul_comm]; exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_choose k (by omega))))
      (by exact_mod_cast Nat.choose_pos (by omega))
  obtain ⟨x, hx⟩: ∃ x, x = Real.exp (1/k) := ⟨_, rfl⟩
  have x1:1 < x := hx ▸ Real.one_lt_exp_iff.2 (by positivity)
  have a: #(idlInc n m l) • x⁻¹^m ≤ ∏ r:Fin n, ∑ t ∈ range (m+1), (x⁻¹^(2*r.1+1))^t := by
    rw [prod_univ_sum]
    refine (card_nsmul_le_sum _ _ _ fun S h => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun _ _ _ => by positivity)
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← (mem_filter.1 h).2.1, wt, mul_comm, le_refl]
  have b := a.trans (prod_le_prod₀ (fun _ _ => by positivity) (g := fun r:Fin n =>
    ((r+1+k:ℝ)^2/((r+1)*(r+1+2*k)))^2) fun r _ => by
      obtain ⟨u, hu⟩: ∃ u:ℝ, u*k = r+1 := ⟨_, div_mul_cancel₀ _ k1A.ne'⟩
      have u0:0 < u := by by_contra q; nlinarith [r.1.cast_nonneg (α := ℝ)]
      have e:1+u+u^2/2 ≤ x^(2*r.1+1) := (Real.quadratic_le_exp_of_nonneg u0.le).trans (by
        rw [hx, ← Real.exp_nat_mul]; gcongr; rw [mul_one_div, le_div_iff₀ k1A]; push_cast
        linarith [r.1.cast_nonneg (α := ℝ)])
      rw [inv_pow, ← hu, show (u*k+k)^2/(u*k*(u*k+2*k)) = (u+1)^2/(u*(u+2)) by field_simp,
        div_pow, le_div_iff₀ (by positivity)]
      generalize x^_ = y at *
      have y0A:0 < y := by nlinarith
      have g := congrArg (y * ·) (mul_neg_geom_sum y⁻¹ (m+1))
      simp only [← mul_assoc, mul_sub, mul_inv_cancel₀ y0A.ne'] at g
      have s1:1 ≤ ∑ t ∈ range (m+1), y⁻¹^t := by rw [sum_range_succ']; simp; positivity
      generalize ∑ t ∈ range (m+1), y⁻¹^t = s at *
      have:(s-1)*(u*(u+2)) ≤ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.2 s1), (by positivity:0 < y*y⁻¹^(m+1))]
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity:0 ≤ u*(u+2))])
  rw [prod_pow, ← prod_range fun r => (r+1+k:ℝ)^2/((r+1)*(r+1+2*k)), nsmul_eq_mul, inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at b
  refine b.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) t2 2) (?_:_ ≤ (2^2:ℝ)^k) (by positivity)
    (by positivity)).trans_eq (by rw [← pow_mul 2 2 k]; ring))
  refine (pow_le_pow_right₀ x1.le hk).trans ?_
  rw [pow_mul, hx, ← Real.exp_nat_mul, mul_one_div_cancel k1A.ne']; gcongr
  have := Real.add_one_le_exp (-(1/2)); have h := Real.exp_pos (1/2)
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) h] at this
  rw [← add_halves 1, Real.exp_add]; nlinarith
/-- 对k归纳估计基数的上界 -/
lemma idealInc9 (n m l k:ℕ): #(idlInc n m l)^k ≤ #(idlInc (n*k) (k*k*m) (k*l)) := by
  rw [← Fintype.card_piFinset_const]
  refine card_le_card_of_injOn (fun f i => f (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1) (fun f h => ?_)
    fun f _ g _ e => funext₂ fun a b => by simpa using congrFun e (finProdFinEquiv (b, a))
  have h := fun a => (mem_filter.1 (Fintype.mem_piFinset.1 h a)).2
  have e:wt (fun i => f (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1) = k*k*m := by
    rw [wt, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    have o: ∀ k, ∑ a:Fin k, (2*a.1+1) = k*k := fun k => by
      induction k with | zero => rfl | succ k i => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, i]; simp; ring
    have := sum_congr rfl fun a (_:a ∈ univ) => show ∑ r, f a r*(2*(a+k*r)+1)+k*l =
      k*m+(2*a+1)*l by
        rw [← (h a).1, ← (h a).2]; simp only [wt, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    simp only [sum_add_distrib (f := fun _ => k*m), sum_add_distrib (g := fun _ => k*l), ← sum_mul, o] at this
    simpa [mul_assoc] using this
  refine mem_filter.2 ⟨degIff e.le, e, ?_⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]; simp [(h _).2]
/-- 选取c控制0 -/
lemma rankLePow: ∃ c:ℝ, 0 < c ∧ (∀ n m l, (#(idlInc n m l):ℝ) ≤ 2^(c * √m)) ∧
    (∀ n j, (#(asLeRk n j):ℝ) ≤ (j+1)^4*2^(c * √(2*j))) ∧
    ∀ c' < c, 0 < c' → ∃ m:ℕ, 0 < m ∧ ∀ k:ℕ, ∃ n l, 2^(c' * √m*k) ≤ (#(idlInc n (k*k*m) l):ℝ) := by
  let f:ℕ × ℕ × ℕ → ℝ := fun p => Real.logb 2 #(idlInc p.1 p.2.1 p.2.2) / √p.2.1
  have logAbs: ∀ (N:ℕ) (r:ℝ), 0 ≤ r → (Real.logb 2 N ≤ r ↔ (N:ℝ) ≤ 2^r) := fun N r tendstoGtAtTop => by
    rcases N with _ | N
    · simp [tendstoGtAtTop]; positivity
    · exact Real.logb_le_iff_le_rpow one_lt_two (by positivity)
  have valLePow:BddAbove (Set.range f) := ⟨12, by
    rintro _ ⟨⟨n, m, l⟩, rfl⟩
    rcases m.eq_zero_or_pos with rfl | m0
    · simp [f]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((logAbs _ _ (by positivity)).2
      ((idealLePow2 n m l _ m.sqrt.succ_pos m.lt_succ_sqrt.le).trans ?_))
    rw [← Real.rpow_natCast]; gcongr; · norm_num
    have := Real.nat_sqrt_le_real_sqrt (a := m)
    have := Real.one_le_sqrt.2 (show (1:ℝ) ≤ m by exact_mod_cast m0)
    push_cast; linarith⟩
  have c0:0 < iSup f := lt_of_lt_of_le (div_pos (Real.logb_pos one_lt_two (by
    exact_mod_cast one_lt_card.2 ⟨![1, 0, 1], by simp [idlInc, powInj, wt, Fin.sum_univ_succ, Fin.forall_fin_succ],
      ![0, 2, 0], by simp [idlInc, powInj, wt, Fin.sum_univ_succ, Fin.forall_fin_succ], by simp⟩)) (by simp))
    (le_ciSup valLePow (3, 6, 2))
  have up: ∀ n m l, (#(idlInc n m l):ℝ) ≤ 2^(iSup f * √m) := fun n m l => by
    rcases m.eq_zero_or_pos with rfl | m0
    · simpa using (show #(idlInc n 0 l) ≤ _ from card_filter_le ..).trans (by simp [powInj]: #(powInj (n := n) 0) ≤ 1)
    exact (logAbs _ _ (by positivity)).1 ((div_le_iff₀ (by positivity)).1 (le_ciSup valLePow (n, m, l)))
  refine ⟨_, c0, up, fun n j => ?_, fun c' h c1 => ?_⟩
  · have lw: ∀ S:Fin n → ℕ, ∑ r, S r ≤ wt S := fun S => sum_le_sum fun r _ => by nlinarith
    refine (Nat.cast_le.2 ((card_le_card (t := ({p ∈ (range (j+1) ×ˢ range (j+1)) ×ˢ range (j+1) ×ˢ range (j+1) |
      p.1.1+p.2.1 ≤ j}).biUnion fun p => idlInc n p.1.1 p.1.2 ×ˢ idlInc n p.2.1 p.2.2) fun p h => ?_).trans
      card_biUnion_le)).trans ?_
    · have := (mem_filter.1 h).2; have := lw p.1; have := lw p.2
      exact mem_biUnion.2 ⟨((wt p.1, ∑ r, p.1 r), wt p.2, ∑ r, p.2 r), by simp; omega, by simp [idlInc, degIff]⟩
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (2^(iSup f * √(2*j))) fun p h => ?_).trans ?_
    · have:(p.1.1+p.2.1:ℝ) ≤ j := by exact_mod_cast (mem_filter.1 h).2
      rw [card_product, Nat.cast_mul]
      refine (mul_le_mul (up ..) (up ..) (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos, ← mul_add]; gcongr; · norm_num
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sq_sqrt p.1.1.cast_nonneg, Real.sq_sqrt p.2.1.cast_nonneg, sq_nonneg (√p.1.1 - √p.2.1)]
    · rw [nsmul_eq_mul]; gcongr
      exact_mod_cast (card_filter_le ..).trans_eq (by simp; ring)
  obtain ⟨⟨n, m, l⟩, h⟩ := exists_lt_of_lt_ciSup h
  have m0:0 < m := m.eq_zero_or_pos.resolve_left (by rintro rfl; simp [f] at h; linarith)
  refine ⟨m, m0, fun k => ⟨_, _, le_trans ?_ (Nat.cast_le.2 (idealInc9 n m l k))⟩⟩
  rw [Real.rpow_mul_natCast two_pos.le, Nat.cast_pow]; gcongr
  exact le_of_not_ge fun e => h.not_ge (div_le_of_le_mul₀ (by positivity) c1.le ((logAbs _ _ (by positivity)).2 e))
variable {K V X Y ι:Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] {φ:TensObj K V → ℝ} [Fintype X]
  [Fintype Y] [Fintype ι]
/-- 用2的幂控制和式 -/
lemma matLePow9 (h:smSMon φ) {l m r:ℝ} (hl:(Fintype.card X:ℝ) ≤ 2^l) (hm:(Fintype.card Y:ℝ) ≤ 2^m)
    (hr:(Fintype.card ι:ℝ) ≤ 2^r) (a b c e p q:V) (α β:X × Y → ι → K) :
    φ (mat26 (q4A a b c e fun x y z w => ∑ i, α (x, y) i*β (z, w) i)) ≤
      2^(l*d φ a p+m*d φ b p+l*d φ c q+m*d φ e q+r*d φ p q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.matBd83 hl a b c e p _).trans ?_; gcongr
  refine (h.matBd83 hm _ _ _ _ p _).trans ?_; gcongr
  refine (h.matBd83 hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.matBd83 hm _ _ _ _ q _).trans ?_; gcongr
  exact h.uNeRk hr p q (fun s:X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2
/-- 用二次项和加权距离和控制两组点的距离。 -/
def QuadDistBound {Y:Type} (d:Y → Y → ℝ) (x y θ:ℝ) (a b c e p p' q q':Y):Prop :=
  θ*(2*(x*d a c+y*d e b)) ≤ θ*(x*(d a p+d c p'+d a q+d c q')+y*(d b p+d e p'+d e q+d b q'))
    + x^2+y^2+θ^2*(d p p'^2+d q q'^2)/2
set_option maxHeartbeats 600000 in
/-- 用e2推出ValSr -/
lemma leLeLeftLeTendsto (h:smSMon φ) (x y:ℕ) {θ:ℝ} (valueNeZero_6:0 < θ) (a b c e p p' q q'):QuadDistBound (d φ) x y θ a b c e p p' q q' := by
  obtain ⟨κ, padicAlgCl_21, g1, g2, contMap⟩ := rankLePow
  refine le_of_mul_le_mul_left (le_of_tendsto (x := 𝓝[<] κ) ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT padicAlgCl_21) fun κ' k => ?_)) padicAlgCl_21
  obtain ⟨m, m0, contMap⟩ := contMap κ' k.2 k.1
  have s0:0 < √m := by positivity
  refine le_of_mul_le_mul_left (indAllA (aNonpos (C := (4*((x*x+y*y)*m)+1)^12) 24 (by positivity)
    fun t => ?_)) (by positivity:0 < 2 * √m/θ)
  obtain ⟨n, l, a1⟩ := contMap (t*x); obtain ⟨n', l', a2⟩ := contMap (t*y)
  obtain ⟨Ψ, h1, h2⟩ := mvPGtBit K n (t*x*(t*x)*m) l n' (t*y*(t*y)*m) l'
  have cd: ∀ {n l} {k:ℕ}, 2^(κ' * √m*k) ≤ (#(idlInc n (k*k*m) l):ℝ) →
      2^(κ' * √m*k*2) ≤ (Fintype.card (idlInc n (k*k*m) l × idlInc n (k*k*m) l):ℝ) ∧
      (Fintype.card (idlInc n (k*k*m) l × idlInc n (k*k*m) l):ℝ) ≤ 2^(κ*(k * √m)*2) := fun {n l k} H => by
    have := g1 n (k*k*m) l
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_mul, Real.sqrt_mul_self k.cast_nonneg] at this
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_two, Real.rpow_add two_pos]
    constructor <;> gcongr
  have hD:((4*(t*x*(t*x)*m+t*y*(t*y)*m):ℕ):ℝ) = 4*((x*x+y*y)*m)*t^2 := by
    push_cast; ring
  generalize 4*(_+_) = D at *
  obtain ⟨L, hL⟩: ∃ L:ℝ, (D+1:ℝ) = 2^L := ⟨_, (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm⟩
  have hLNonneg:0 ≤ L := indAllA (by rw [← hL]; simp)
  have cr: ∀ n, ∀ j ≤ D, (Fintype.card (asLeRk n j × Fin (j+1)):ℝ) ≤ 2^(L*(5:ℕ)+κ * √(2*j)) := fun n j hj => by
    rw [Real.rpow_add two_pos, Real.rpow_mul_natCast two_pos.le, ← hL, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, pow_succ, mul_right_comm]
    push_cast; gcongr; refine (g2 n j).trans ?_; gcongr
  obtain ⟨j, valuationBound⟩ := Finite.exists_max fun j:Fin (D+1) => φ (mat26 (q4A a e c b fun x y z w => Ψ j (x, y) (z, w)))
  have lo := mul_le_mul (h.powLeMat11 (cd a1).1 a c c) (h.powLeMat11 (cd a2).1 e b b) (by positivity) (h.valNonneg3 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have lo := lo.trans (le_trans (h.midFldGt (fun _ s => (s.1, s.2, s.1, s.2)) fun z => by
    simp [kronMapEqTr, aevalId, q4A, adjTop, ← ite_and, and_comm]) (h.infLeHt (G := q4A a e c b
    fun x y z w => if (x, y) = (z, w) then 1 else 0) _ (fun z => by simp only [q4A, ← h1, sum_range]) valuationBound))
  obtain ⟨⟨k1A, α, β, e1⟩, k2A, α', β', e2⟩ := h2 j j.is_le
  have u1 := matLePow9 h (cd a1).2 (cd a2).2 (cr k1A j j.is_le) a e c b q q' α β
  have primrecGtUnpair := le_trans (h.midFldGt (S := q4A a e c b fun x y z w => Ψ j (x, y) (z, w)) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun z => by exact e2 (_, _) (_, _)) (matLePow9 h (cd a1).2 (cd a2).2 (cr k2A _ (D.sub_le j)) a b c e p p' α' β')
  simp only [← e1] at u1
  rw [Fintype.card_fin, Nat.cast_succ, hL] at lo
  have u1 := lo.trans (mul_le_mul_of_nonneg_left u1 (by positivity))
  have primrecGtUnpair := lo.trans (mul_le_mul_of_nonneg_left primrecGtUnpair (by positivity))
  rw [← Real.rpow_add two_pos] at u1 primrecGtUnpair
  have u := add_le_add (indAllA u1) (indAllA primrecGtUnpair)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_:(2:ℝ)^(L*(12:ℕ)) ≤ _) (by positivity))
  swap
  · rw [Real.rpow_mul_natCast two_pos.le, ← hL, hD, pow_mul _ 2 12, ← mul_pow]; gcongr
    nlinarith [(by positivity:(0:ℝ) ≤ (x*x+y*y)*m*(2*t+1)), t.cast_nonneg (α := ℝ)]
  rw [← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos]
  gcongr; · norm_num
  rcases t.eq_zero_or_pos with rfl | t0
  · simpa
  have r := add_le_add (Real.sq_sqrt (by positivity:(0:ℝ) ≤ 2*j)).le
    (Real.sq_sqrt (by positivity:(0:ℝ) ≤ 2*(D-j:ℕ))).le
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' j.is_le, hD, ← Real.mul_self_sqrt m.cast_nonneg] at r
  have b1A := mul_le_mul_of_nonneg_left (h.oneBd66 p p') hLNonneg; have b2A := mul_le_mul_of_nonneg_left (h.oneBd66 q q') hLNonneg
  change _*d φ a c+_*d φ e b+(_*d φ a c+_*d φ e b) ≤ _ at u
  generalize √(2*j:ℝ) = r1, √(2*(D-j:ℕ):ℝ) = r2, √m = s at *
  have:r1*d φ q q'+r2*d φ p p' ≤ 2*s/θ*t*(x^2+y^2+θ^2*(d φ p p'^2+d φ q q'^2)/2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity:0 < 4*s*t*θ)
    rw [← mul_assoc, show 4*s*t*θ*(2*s/θ*t) = 8*s^2*t^2 by field_simp; ring]
    linarith [sq_nonneg (r1-2*s*t*θ*d φ q q'), sq_nonneg (r2-2*s*t*θ*d φ p p')]
  have := mul_le_mul_of_nonneg_left this padicAlgCl_21.le
  have e: ∀ u v, 2*s/θ*(u*(θ*v)) = 2*s*u*v := fun u v => by field_simp
  simp only [id, mul_add κ, mul_add (2*s/θ), e]; push_cast at u ⊢
  linarith
set_option maxHeartbeats 1000000 in
/-- 推出ValSr D x y 1 a b c e p p' q q' -/
theorem mulEqInr {Y D} (h:Spec K Y D) {x y:ℝ} (x0:0 ≤ x) (y0A:0 ≤ y) (a b c e p p' q q') :
    QuadDistBound D x y 1 a b c e p p' q q' := by
  have k: ∀ (x y:ℕ) θ, 0 < θ → QuadDistBound D x y θ a b c e p p' q q' := fun x y θ valueNeZero_6 =>
    closure_minimal (t := {D | QuadDistBound D x y θ a b c e p p' q q'}) (by
      rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
      have := leLeLeftLeTendsto h x y (mul_pos valueNeZero_6 s0) (f a) (f b) (f c) (f e) (f p) (f p') (f q) (f q')
      simp only [QuadDistBound, Set.mem_ofPred_eq] at this ⊢; linarith) (isClosed_le (by fun_prop) (by fun_prop)) h
  refine IsClosed.mem_of_tendsto (s := {z:ℝ × ℝ | QuadDistBound D z.1 z.2 1 a b c e p p' q q'}) (isClosed_le (by fun_prop)
    (by fun_prop)) ((tendsto_nat_floor_mul_div_atTop x0).prodMk_nhds (tendsto_nat_floor_mul_div_atTop y0A)) ?_
  filter_upwards [eventually_gt_atTop 0] with θ valueNeZero_6
  have := k ⌊x*θ⌋₊ ⌊y*θ⌋₊ θ valueNeZero_6
  simp only [QuadDistBound] at this ⊢
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (this.trans_eq ?_)) (pow_pos valueNeZero_6 2) <;> field_simp
variable {N:ℝ × ℝ → ℝ} (n:M.mat2 (Spec K) N)
include n
/-- 反证证N保持加法 -/
theorem evalEqSum_2 (u v):N (u+v)^2+N (u-v)^2 = 2*N u^2+2*N v^2 := by
  have I := spec7 K
  have n0: ∀ u, 0 ≤ N u := fun u => by simpa using I.nonnegativeA n.1 u 0
  have two: ∀ u, N (u+u) = 2*N u := fun u => by rw [← two_smul ℝ, n.2.1 _ two_pos.le]
  have smA: ∀ s δ (k:ℕ), 0 < k → ∃ z, k*(N (z+δ)+N (z-δ)+2*N s) ≤ k*(2*N (z+s))+6*N δ :=
    fun s δ k mvPA => by
      let g:ℕ → ℝ × ℝ := fun j => (k*k:ℝ) • s+(j:ℝ) • δ
      have g1: ∀ j, g (j+1) = g j+δ := fun j => by simp only [g]; push_cast; module
      obtain ⟨j, hj, H⟩ := exists_le_of_sum_le (s := range k) (g := fun _ => 2*N δ) (f := fun j =>
        k*((N (g (j+1+1))-N (g (j+1)))-(N (g (j+1))-N (g j)))) (by simp [mvPA.ne']) (by
          rw [← mul_sum, sum_range_sub fun j => N (g (j+1))-N (g j), sum_const, card_range, nsmul_eq_mul, g1, g1]
          have := n.add I (g 0+δ) (-δ); rw [n.exAlgClos I, add_neg_cancel_right] at this
          gcongr; linarith [n.add I (g k) δ])
      refine ⟨g (j+1), ?_⟩
      rw [← g1, sub_eq_of_eq_add (g1 j)]
      have a := n.add I ((k*k:ℝ) • (g (j+1)+s)) ((j+1:ℝ) • δ)
      have b := n.add I (g (j+1)) (-((j+1:ℝ) • δ))
      rw [show _+_ = (k*k+1:ℝ) • g (j+1) by simp only [g]; push_cast; module] at a
      rw [n.exAlgClos I, show _+_ = (k*k:ℝ) • s by simp only [g]; push_cast; module] at b
      simp (disch := positivity) only [n.2.1] at a b
      have c := mul_le_mul_of_nonneg_right (show (j+1:ℝ) ≤ k by exact_mod_cast mem_range.1 hj) (n0 δ)
      have:k*(N (g (j+1))+N s) ≤ k*N (g (j+1)+s)+2*N δ :=
        le_of_mul_le_mul_left (by linarith) (by positivity:(0:ℝ) < k)
      linarith
  have key: ∀ s δ, 2*N s^2+2*N δ^2 ≤ N (s+δ)^2+N (s-δ)^2 := fun s δ => by
    by_contra q
    have q := sub_pos.2 (not_le.1 q)
    obtain ⟨k, hk⟩ := exists_nat_gt (24*N s*N δ/_)
    have mvPA:0 < k := by exact_mod_cast (div_nonneg (by have := n0 s; have := n0 δ; positivity) q.le).trans_lt hk
    rw [div_lt_iff₀ q] at hk
    obtain ⟨z, a⟩ := smA s δ k mvPA; obtain ⟨w, b⟩ := smA δ s k mvPA
    have := mulEqInr n.1 (n0 (s+s)) (n0 (δ+δ)) (z+s) (w+δ) (-(z+s)) (-(w+δ)) (s+δ) (-(s+δ)) (s-δ) (-(s-δ))
    have e1: ∀ a b, N (-a-b) = N (a+b) := fun a b => by rw [← n.exAlgClos I]; congr 1; abel
    have e2: ∀ a b, N (-a - -b) = N (a-b) := fun a b => by rw [← n.exAlgClos I]; congr 1; abel
    simp only [QuadDistBound, e2] at this
    simp only [e1, sub_neg_eq_add, two] at this
    rw [show z+s-(s+δ) = z-δ by abel, show z+s-(s-δ) = z+δ by abel,
      show w+δ-(s+δ) = w-s by abel, show w+δ+(s-δ) = w+s by abel] at this
    linarith [mul_le_mul_of_nonneg_left this k.cast_nonneg, mul_le_mul_of_nonneg_left a (n0 s),
      mul_le_mul_of_nonneg_left b (n0 δ)]
  have := key (u+v) (u-v)
  rw [show u+v+(u-v) = u+u by abel, show u+v-(u-v) = v+v by abel, two, two] at this
  linarith [key u v]
omit n
end
end valSr
end

/- Q.M64183 -/
section
namespace valSr
open Finset MulSec Filter Topology
noncomputable section
variable {K V J X Y:Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y] {φ:TensObj K V → ℝ}
/-- 赋予V ⊕ J默认元 -/
instance:Inhabited (V ⊕ J) := ⟨.inl default⟩
/-- 用求和定义cjA -/
def cjA (f:J → X → K) (T:(V ⊕ J → X) → K) (x:V → X):K := ∑ t:J → X, (∏ j, f j (t j))*T (Sum.elim x t)
/-- 将z (.inl v)代入T -/
def natEqQ (J:Type) (T:(V → X) → K) (z:V ⊕ J → X):K := T fun v => z (.inl v)
omit [Inhabited V] in
/-- 选取f满足MesEquiv -/
lemma exInrInl {S:(V ⊕ J → X) → K} {T:(V ⊕ J → Y) → K} (h:MesEquiv S T) (f): ∃ f', MesEquiv (cjA f S) (cjA f' T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j s => ∑ t, f j t*A (.inr j) t s, fun v => A (.inl v), fun x => ?_⟩
  simp only [cjA, hA, Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm, ← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum_type, prod_mul_distrib]
  show _*((∏ v, A _ (x v) (y v))*(∏ j, A _ (t j) (s j))*T (Sum.elim y s)) = _
  ring
omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- 用外延性证连乘保持Y -/
lemma elimGt33 (f:J → X × Y → K) (S:(V ⊕ J → X) → K) (T:(V ⊕ J → Y) → K) (x):cjA f (kronMapEqTr S T) x =
    ∑ s:J → X, ∑ t:J → Y, (∏ j, f j (s j, t j))*(S (Sum.elim (fun v => (x v).1) s) *
      T (Sum.elim (fun v => (x v).2) t)) := by
  rw [cjA, ← (Equiv.arrowProdEquivProdArrow J (fun _ => X) (fun _ => Y)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [kronMapEqTr]; congr 3 <;> ext (_ | _) <;> rfl
omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- 逐项证cjA与kronMapEqTr换序 -/
lemma sum159 (f:J → X × Y → K) (S:(V → X) → K) (T:(V ⊕ J → Y) → K) :
    cjA f (kronMapEqTr (natEqQ J S) T) = kronMapEqTr S (cjA (fun j t => ∑ s, f j (s, t)) T) := funext fun x => by
  rw [elimGt33, sum_comm]
  simp only [kronMapEqTr, cjA, Fintype.prod_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_left_comm ..
variable {Z:Type} {D:Z → Z → ℝ} (h:Spec K Z D)
include h
/-- 清分母估计和的上界 -/
lemma unifPts8 {γ:ℝ → Z} {l:ℝ} (analyticAtA:0 < l)
    (g: ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s-t| * l) (z) :
    2*D (γ 0) z^2+2*l^2 ≤ D (γ 1) z^2+D (γ (-1)) z^2 := by
  have I := spec7 K
  obtain ⟨N, n, n0, n1⟩ := M.LocMes.flat I (L := fun s => l⁻¹*D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 analyticAtA), fun s a t b => by simp only [g s a t b]; field_simp, fun _ => rfl⟩
  have nn: ∀ u, 0 ≤ N u := fun u => by simpa using I.nonnegativeA n.1 u 0
  have := (evalEqSum_2 n (0, -1) (1, 0)).ge.trans (add_le_add
    (pow_le_pow_left₀ (nn _) (by simpa using n1 1 (by norm_num)) 2)
    (pow_le_pow_left₀ (nn _) (by simpa using n1 (-1) (by norm_num)) 2))
  rw [n0, n.2.2] at this; field_simp at this; linarith
/-- 用和控制D x v^2+D y u^2 -/
lemma powBd300 (x y v u):D x v^2+D y u^2 ≤ D x y^2+D v y^2+D v u^2+D x u^2 := by
  have I := spec7 K
  obtain ⟨Z, E, i, m, hZImpl, hi, m1, prodEqMul, -⟩ := I.sat h
  have hm: ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x v r) (m x v r') = |r-r'| * D x v :=
    fun r hr r' hr' => by
      refine le_antisymm (prodEqMul x v r hr r' hr') ?_
      have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
      rw [hi] at a1 a2
      rw [← abs_of_nonneg (I.nonnegativeA h x v), ← abs_mul, abs_le]
      constructor <;> linarith [I.triA hZImpl (i x) (m x v r) (m x v r'), I.triA hZImpl (i x) (m x v r') (m x v r),
        I.comm hZImpl (m x v r) (m x v r')]
  have k: ∀ z, 2*E (m x v (1/2)) (i z)^2+D x v^2/2 ≤ D x z^2+D v z^2 := fun z => by
    have a1:E (m x v 0) (i z) ≤ D x z := by
      linarith [I.triA hZImpl (m x v 0) (i x) (i z), I.comm hZImpl (m x v 0) (i x), (m1 x v 0 (by simp)).1, hi x z]
    have a2:E (m x v 1) (i z) ≤ D v z := by
      linarith [I.triA hZImpl (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]
    have a1 := pow_le_pow_left₀ (I.nonnegativeA hZImpl ..) a1 2; have a2 := pow_le_pow_left₀ (I.nonnegativeA hZImpl ..) a2 2
    rcases (I.nonnegativeA h x v).eq_or_lt with analyticAtA | analyticAtA
    · have b := fun r hr => pow_le_pow_left₀ (I.nonnegativeA hZImpl ..) ((I.triA hZImpl (m x v (1/2)) (m x v r) (i z)).trans_eq
        (by rw [hm _ (by norm_num) r hr, ← analyticAtA, mul_zero, zero_add])) 2
      rw [← analyticAtA]; linarith [b 0 (by simp), b 1 (by simp)]
    have b := fun (c σ:ℝ) (e: |σ| = 1/4) (H: ∀ s ∈ Set.Icc (-1:ℝ) 2, c+s*σ ∈ Set.Icc (0:ℝ) 1) =>
      unifPts8 hZImpl (γ := fun s => m x v (c+s*σ)) (l := D x v/4) (by positivity) (fun s a t b => by
        rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]; ring) (i z)
    have b1A := b (1/4) (1/4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have b2A := b (1/2) (1/4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have b3A := b (3/4) (-(1/4)) (by norm_num) fun s a => ⟨by linarith [a.2], by linarith [a.1]⟩
    norm_num at b1A b2A b3A ⊢; linarith
  have := pow_le_pow_left₀ (I.nonnegativeA hZImpl ..) (I.triA hZImpl (i y) (m x v (1/2)) (i u)) 2
  rw [hi, I.comm hZImpl (i y)] at this
  linarith [k y, k u, sq_nonneg (E (m x v (1/2)) (i y)-E (m x v (1/2)) (i u))]
omit h
variable {L P Q Θ:Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype Q] [Fintype Θ]
end
end valSr
end

/- Q.M92097 -/
section
namespace CatIsMaxIff.MatZeroLocus
open Finset Filter Topology valSr
variable {K:Type} [Field K] {Z:Type} {D:Z → Z → ℝ}
/-- 选取Y满足Spec -/
lemma inrBd (h:Spec K Z D): ∃ (Y:Type) (E:Y → Y → ℝ) (i:Z → Y) (m:Z → Z → ℝ → Y), Spec K Y E ∧
    (∀ u v, E (i u) (i v) = D u v) ∧ (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.IsPrTrdeg E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x y r) (m x y r') = |r-r'| * D x y := by
  have I := spec7 K
  obtain ⟨Y, E, i, m, hZImpl, hi, m1, prodEqMul, -⟩ := I.sat h
  refine ⟨Y, E, i, m, hZImpl, hi, m1, fun x v r hr r' hr' => le_antisymm (prodEqMul x v r hr r' hr') ?_⟩
  have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
  rw [hi] at a1 a2
  rw [← abs_of_nonneg (I.nonnegativeA h x v), ← abs_mul, abs_le]
  constructor <;> linarith [I.triA hZImpl (i x) (m x v r) (m x v r'), I.triA hZImpl (i x) (m x v r') (m x v r),
    I.comm hZImpl (m x v r) (m x v r')]
/-- 用和控制D c z平方 -/
lemma cat (h:Spec K Z D) {x v r c} (hr:r ∈ Set.Icc (0:ℝ) 1) (e:M.IsPrTrdeg D x v r c) (z) :
    D c z^2 ≤ (1-r)*D x z^2+r*D v z^2-r*(1-r)*D x v^2 := by
  have I := spec7 K
  rcases (I.nonnegativeA h x v).eq_or_lt with analyticAtA | analyticAtA
  · rw [M.IsPrTrdeg, ← analyticAtA, mul_zero, mul_zero] at e
    have a := pow_le_pow_left₀ (I.nonnegativeA h ..) ((I.triA h c x z).trans_eq (by rw [I.comm h c, e.1, zero_add])) 2
    have b := pow_le_pow_left₀ (I.nonnegativeA h ..) ((I.triA h c v z).trans_eq (by rw [e.2, zero_add])) 2
    rw [← analyticAtA]; nlinarith [hr.1, hr.2]
  obtain ⟨Y, E, i, m, hY, hi, m1, prodEqMul⟩ := inrBd h
  have eq: ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c, M.IsPrTrdeg D x v s c → E (m x v s) (i z) = D c z := fun s hs c e => by
    have := I.toPE hY (c := i c) (by simpa only [M.IsPrTrdeg, hi] using e) (m1 x v s hs)
    linarith [hi c z, I.triA hY (i c) (m x v s) (i z), I.triA hY (m x v s) (i c) (i z), I.comm hY (i c) (m x v s)]
  have addBd2:ContinuousOn (fun s => E (m x v s) (i z)) (Set.Icc 0 1) :=
    (LipschitzOnWith.of_le_add_mul' (D x v) fun s a t b => by
      rw [Real.dist_eq, mul_comm, ← prodEqMul x v s a t b, add_comm]; exact I.triA hY ..).continuousOn
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, a, valuationBound⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ ((addBd2.pow 2).add (g := fun s => s*(1-s) *
    (D x v^2-ε)-(1-s)*D x z^2-s*D v z^2) (by fun_prop))
  rw [isMaxOn_iff] at valuationBound
  simp only [Pi.add_apply, Pi.pow_apply] at valuationBound
  have k := valuationBound r hr
  rw [eq r hr c e] at k
  have:r*(1-r)*ε ≤ ε := mul_le_of_le_one_left ε0.le (by linarith [hr.2, sq_nonneg r])
  rcases a.1.eq_or_lt with rfl | s0
  · rw [eq 0 a x (by simp [M.IsPrTrdeg, I.self h])] at k; linarith
  rcases a.2.eq_or_lt with rfl | s1
  · rw [eq 1 a v (by simp [M.IsPrTrdeg, I.self h])] at k; linarith
  obtain ⟨σ, hValueNonneg_29, H⟩: ∃ σ, 0 < σ ∧ ∀ t ∈ Set.Icc (-1:ℝ) 2, s+t*σ ∈ Set.Icc (0:ℝ) 1 := by
    have := mul_pos s0 (sub_pos.2 s1)
    exact ⟨s*(1-s)/2, by positivity, fun t b => ⟨by nlinarith [b.1], by nlinarith [b.2]⟩⟩
  have := unifPts8 hY (γ := fun t => m x v (s+t*σ)) (mul_pos hValueNonneg_29 analyticAtA) (fun s a t b => by
    rw [prodEqMul _ _ _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hValueNonneg_29, mul_assoc]) (i z)
  rw [zero_mul, add_zero] at this
  linarith [valuationBound _ (H 1 (by norm_num)), valuationBound _ (H (-1) (by norm_num)), mul_pos (mul_pos hValueNonneg_29 hValueNonneg_29) ε0]
end CatIsMaxIff.MatZeroLocus
end

/- Q.M96863 -/
section
namespace IntCen
/-- Val含K及i1A -/
class Val where
  K:Type
  [i1A:Field K]
  [i2A:Fintype K]
/-- 为@Val.i1A给出projectionType16 -/
instance gi2482x20x0:projectionType16 @Val.i1A := @Val.i1A
/-- 为@Val.i2A给出projectionType16 -/
instance gi2482x20x1:projectionType16 @Val.i2A := @Val.i2A
open Finset MulSec Classical
open W (F)
open Comp (CompH fldNorm sumE powLt)
end IntCen
end

/- Q.M84779 -/
section
namespace IntCen
open Finset MulSec hPow7 Classical
open W (F)
open Comp (CompH)
noncomputable section
/-- 用基数定义rkLeMinpoly -/
def rkLeMinpoly {J:Type} [Fintype J] (S:J → Prop) (j:J):ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V:Type} [Fintype J] [Zero V] {S:J → Prop} {v:J → V} {i j:J}
/-- 用基数控制rkLeMinpoly -/
lemma cardLtFinLt (h:S j):rkLeMinpoly S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
/-- 反证得i=j -/
lemma iEqJ (h:S i) (h':S j) (e:rkLeMinpoly S i = rkLeMinpoly S j):i = j := by
  have k: ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → rkLeMinpoly S i < rkLeMinpoly S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
end
end
end IntCen
end

/- Q.M11462 -/
section
namespace IntCen
open Finset MulSec hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 要求存在g满足有界条件 -/
def LocPos:Prop := ∀ a k, k ≤ a*a → ∃ (g:Fin (2*4^a) → zMod k) (m C:ℕ),
  ∀ (J:Type) [Fintype J] (loc:J → zMod k), ∃ (pos:ℕ → J → zMod k) (mv:ℕ → J → Option (Fin (2*4^a))),
    pos 0 = loc ∧ (∀ i j, pos (i+1) j = pos i j+(mv i j).elim 0 g) ∧
    4^a * ∑ u, ∑ p, (∑ i:Fin m, #{j | pos i j = u ∧ mv i j = some p})^2 ≤
      1000 * ∑ u, #{j | loc j = u}^2+C ∧
    ∀ v, 2^k * #{j | pos m j = v}^2 ≤ 1000 * ∑ u, #{j | loc j = u}^2+C
end
end IntCen
end

/- Q.M63675 -/
section
namespace IntCen
open Finset MulSec
section
variable {k:ℕ}
/-- 选取g满足有界条件 -/
lemma sumBd84 (a:ℕ) (h:k ≤ a*a): ∃ g:Fin (2*4^a) → zMod k, ∀ f:zMod k → ℝ,
    ∑ v, ((∑ p, f (v+g p))/(2*4^a)-(∑ u, f u)/2^k)^2 ≤ 9/16 * ∑ v, f v^2 := by
  obtain ⟨g, hg⟩ := rangeEqTop a h
  let q:Fin (2*4^a) ≃ Fin (4^a) ⊕ Fin (4^a) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun p => (q p).elim g 0, fun f => ?_⟩
  have D0Aux:(0:ℝ) < 4^a := by positivity
  have par: ∀ c:zMod k → ℝ, ∑ u, (∑ ξ, c ξ*mat191 ℝ k ξ u)^2 = 2^k * ∑ ξ, c ξ^2 := fun c => by
    simpa [mat158 _ (0:zMod k), matEqOne29, ← sq] using conv c 0
  obtain ⟨c, c0, hc⟩ := castEqV f
  rw [← c0, mul_div_cancel_right₀ _ (by positivity), sum_congr rfl (g := fun v => (∑ ξ, c ξ *
    ((∑ p, mat191 ℝ k ξ (g p)+4^a)/(2*4^a)-adjTop (ξ = 0))*mat191 ℝ k ξ v)^2) fun v _ => ?_, par]
  · simp only [hc, par]
    rw [mul_left_comm, mul_sum _ _ (9/16:ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => ?_) (by positivity)
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases e:ξ = 0
    · simp [e, matEqOne29, ← two_mul]; norm_num
    have := hg ξ e
    have l := card_nsmul_le_sum univ (fun p => mat191 ℝ k ξ (g p)) (-1) fun p _ => by nlinarith [matEqOne40 (K := ℝ) ξ (g p)]
    simp at l
    simp only [e, valEqZero75, sub_zero]
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · congr 1
    rw [q.sum_comp fun p => f (v+p.elim g 0)]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_comm (c _) (adjTop _), mul_assoc (adjTop _), sum4, matEqOne29,
      mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hc, mat206, mat158 _ (0:zMod k)]
    rw [sum_comm, sum_comm (s := (univ:Finset (Fin _))), ← sum_add_distrib, sum_div]
    congr 1
    refine sum_congr rfl fun ξ _ => ?_
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
end
open hPow7 Classical
open Fintype (card)
/-- 对m归纳证使pos 0与loc相等 -/
lemma posEqLoc {H:Type} [Fintype H] [AddCommGroup H] {D:ℕ} (hD:0 < D) (g:Fin D → H) (hg: ∀ f:H → ℝ,
    ∑ v, ((∑ p, f (v-g p))/D-(∑ u, f u)/card H)^2 ≤ 9/16 * ∑ v, f v^2) (m:ℕ) :
    ∃ C:ℝ, ∀ (J:Type) [Fintype J] (loc:J → H) (S:J → Prop), ∃ (pos:ℕ → J → H) (mv:ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i+1) j = pos i j+(mv i j).elim 0 g) ∧ (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i:Fin m, (#{j | pos i j = u ∧ mv i j = some p}:ℝ))^2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u}:ℝ)^2+C ∧
      ∀ v, card H*(#{j | S j ∧ pos m j = v}:ℝ)^2 ≤
        (40+card H*(45/64)^m) * ∑ u, (#{j | S j ∧ loc j = u}:ℝ)^2+C := by
  have H0:(0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have D0Aux:(0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S => ⟨fun _ => loc, fun _ _ => none, rfl, by simp, by simp, by simp; positivity,
      fun v => ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u => (#{j | S j ∧ loc j = u}:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5/4*C+10*card H*(D+1)^2, fun J _ loc S => ?_⟩
    obtain ⟨γ, hγ⟩: ∃ γ:H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = γ u := ⟨_, fun _ => rfl⟩
    let existsFull:J → Option (Fin D) := fun j =>
      if S j then some ⟨rkLeMinpoly (fun i => S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let sMemMul := fun j => loc j+(existsFull j).elim 0 g
    obtain ⟨μ, hμ⟩: ∃ μ:ℝ, μ = (∑ u, (γ u:ℝ))/card H := ⟨_, rfl⟩
    have valueNeZero_2:0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, a4A, ackBd2⟩ := ih J sMemMul fun j =>
      S j ∧ ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j
    have b1A: ∀ u p, (#{j | loc j = u ∧ existsFull j = some p}:ℝ) ≤ γ u/D+1 := fun u p => by
      have k: ∀ j, loc j = u ∧ existsFull j = some p → (S j ∧ loc j = u) ∧ rkLeMinpoly (fun i => S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [existsFull, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ existsFull j = some p}) (t := range (γ u/D+1))
        (fun j => rkLeMinpoly (fun i => S i ∧ loc i = u) j/D) (fun j hj => by
          have := cardLtFinLt (S := fun i => S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hγ u)))
        fun i hi j hj e => by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact iEqJ (S := fun i => S i ∧ loc i = u) a.1 b.1 (Nat.ext_div_mod e (a.2.trans b.2.symm))
      refine (Nat.cast_le.2 this).trans ?_
      simpa using Nat.cast_div_le
    have b2A: ∀ v, (#{j | S j ∧ sMemMul j = v}:ℝ) ≤ (∑ p, (γ (v-g p):ℝ))/D+D := fun v => by
      refine le_trans ?_ ((sum_le_sum fun p (_:p ∈ univ) => b1A (v-g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj => ?_) card_biUnion_le
      obtain ⟨h, rfl⟩:S j ∧ sMemMul j = v := by simpa using hj
      simp [sMemMul, existsFull, h]
    have b3A: ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ sMemMul j = v}:ℝ)^2 ≤
        9/16 * ∑ v, (γ v:ℝ)^2 := by
      refine (sum_le_sum fun v _ => ?_).trans (hg _)
      have := card_le_card_of_injOn (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧
        sMemMul j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ sMemMul j = v}) (rkLeMinpoly fun i => S i ∧ sMemMul i = v) (fun j hj => by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2 ⟨b, (cardLtFinLt (S := fun i => S i ∧ sMemMul i = sMemMul j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj => iEqJ ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ sMemMul j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have:((t+(⌈μ⌉₊ + D):ℕ):ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (b2A v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have b4A:card H*μ^2 ≤ ∑ v, (γ v:ℝ)^2 := by
      rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq (by rw [card_univ]; ring)
    have hPow294: ∀ x y z w:ℝ, 0 ≤ x → x ≤ y+z+w → x^2 ≤ 10*y^2+10*z^2+5/4*w^2 :=
      fun x y z w h h' => (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y-z), sq_nonneg (4*(y+z)-w)])
    have LatticeSubmoduleCondition:0 ≤ ∑ v, (γ v:ℝ)^2 := by positivity
    simp only [hγ]
    refine ⟨fun i => i.casesOn loc pos, fun i => i.casesOn existsFull mv, rfl, ?_, fun j hj =>
      (a3 j fun h => hj h.1).trans (by simp [sMemMul, existsFull, hj]), ?_, fun v => ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun p _ => hPow294 _ (γ u/D) 1
        (∑ i:Fin m, (#{j | pos i j = u ∧ mv i j = some p}:ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (add_le_add (b1A u p) le_rfl)) D0Aux.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ)*(10*(D*((∑ v, (γ v:ℝ)^2)/D^2))) = 10 * ∑ v, (γ v:ℝ)^2 by
        field_simp]
      have := a4A.trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans b3A) (by norm_num)) _)
      nlinarith [mul_pos H0 D0Aux]
    · have := card_le_card_of_injOn (s := {j | S j ∧ sMemMul j = v ∧ rkLeMinpoly (fun i => S i ∧ sMemMul i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (rkLeMinpoly fun i => S i ∧ sMemMul i = v) (fun j hj => mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj => iEqJ ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k: #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j)
          ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj => ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e: ⌈μ⌉₊ + D ≤ rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl:sMemMul j = v := (this fun h => e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have k2A := mul_le_mul_of_nonneg_left (hPow294 _ μ (D+1) _ (Nat.cast_nonneg _) (((Nat.cast_le (α := ℝ)).2 k).trans (by
        rw [Nat.cast_add, Nat.cast_add]; exact add_le_add_left (by linarith [Nat.ceil_lt_add_one valueNeZero_2]) _))) H0.le
      have k3 := (ackBd2 v).trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans b3A)
        (by positivity)) _)
      replace k3 := (le_of_eq (by congr!):card H*(#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        rkLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ pos m j = v}:ℝ)^2 ≤ _).trans k3
      refine k2A.trans ?_
      rw [pow_succ _ m]
      nlinarith
/-- 逐点证使pos 0与loc相等 -/
theorem sumLtLtOne:LocPos := by
  intro a k h
  obtain ⟨g, hg⟩ := sumBd84 a h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity:(0:ℝ) < 1/2^k) (by norm_num:(45/64:ℝ) < 1)
  obtain ⟨C, hC⟩ := posEqLoc (by positivity) g (fun f => by
    have e: ∀ v w:zMod k, v-w = v+w := fun v w => funext fun i => CharTwo.sub_eq_add ..
    simp only [e]; convert hg f <;> simp) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc => ?_⟩
  obtain ⟨pos, mv, a1, a2, -, a4A, ackBd2⟩ := hC J loc fun _ => True
  have := Nat.le_ceil C
  rw [lt_div_iff₀' (by positivity)] at hm
  have LatticeSubmoduleCondition:0 ≤ ∑ u, (#{j | loc j = u}:ℝ)^2 := by positivity
  refine ⟨pos, mv, a1, a2, (Nat.cast_le (α := ℝ)).1 ?_, fun v => (Nat.cast_le (α := ℝ)).1 ?_⟩
  · have b:(2*4^a:ℕ) * ∑ u, ∑ p, (∑ i:Fin m, (#{j | pos i j = u ∧ mv i j = some p}:ℝ))^2 ≤
      40 * ∑ u, (#{j | loc j = u}:ℝ)^2+C := by convert a4A; simp
    have:0 ≤ 4^a * ∑ u, ∑ p, (∑ i:Fin m, (#{j | pos i j = u ∧ mv i j = some p}:ℝ))^2 := by positivity
    push_cast at b ⊢; linarith
  · have b:2^k*(#{j | pos m j = v}:ℝ)^2 ≤
      (40+2^k*(45/64)^m) * ∑ u, (#{j | loc j = u}:ℝ)^2+C := by convert ackBd2 v <;> simp
    push_cast; nlinarith
end IntCen
end

/- P.M60759 -/
section
open Finset MulSec valSr
namespace APF.SpaceAt
variable {K V J:Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]
/-- 要求PosMatSubD含one及乘积 -/
structure PosMatSubD (φ:TensObj K V → ℝ) (𝒲:Set (TensObj K (V ⊕ J) × ℝ)):Prop where
  one:(1, 1) ∈ 𝒲
  mul: ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1*w'.1, w.2*w'.2) ∈ 𝒲
  pos: ∀ w ∈ 𝒲, 0 < w.2
  le: ∀ w ∈ 𝒲, ∀ f, φ (mat26 (cjA f w.1.f)) ≤ w.2
/-- 用上确界定义lift -/
noncomputable def lift (φ:TensObj K V → ℝ) (𝒲:Set (TensObj K (V ⊕ J) × ℝ)) (U:TensObj K (V ⊕ J)):ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (mat26 (cjA f (kronMapEqTr U.f w.1.f)))/w.2}
variable {φ:TensObj K V → ℝ} {𝒲:Set (TensObj K (V ⊕ J) × ℝ)}
omit [Inhabited V] in
/-- 用w.2控制φ -/
theorem PosMatSubD.small (hw:PosMatSubD φ 𝒲) (h:smSMon φ) (U:TensObj K (V ⊕ J)) (hU:MesEquiv U.f (1 : TensObj K (V ⊕ J)).f) {w} (hm:w ∈ 𝒲) (f) :
    φ (mat26 (cjA f (kronMapEqTr U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := exInrInl ((hU.mul (MesEquiv.reflA w.1.f)).trans (MesEquiv.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.rkBd hf).trans (hw.le w hm f')
/-- 用lift φ 𝒲 U*w.2控制φ -/
theorem PosMatSubD.matLeLift (hw:PosMatSubD φ 𝒲) (h:smSMon φ) (U:TensObj K (V ⊕ J)) {w} (hm:w ∈ 𝒲) (f) :
    φ (mat26 (cjA f (kronMapEqTr U.f w.1.f))) ≤ lift φ 𝒲 U*w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.infLeHt (fun y => cjA f (kronMapEqTr (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (mat26 fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [cjA, kronMapEqTr]
    rw [sum_comm]
    simp
  · convert defaultDistribGt U.f y (1:TensObj K (V ⊕ J)).f (fun _ => ()) one_ne_zero
omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- 改写得lift φ 𝒲 U≤b -/
theorem PosMatSubD.liftIff (hw:PosMatSubD φ 𝒲) (U:TensObj K (V ⊕ J)) {b:ℝ}
    (H: ∀ w ∈ 𝒲, ∀ f, φ (mat26 (cjA f (kronMapEqTr U.f w.1.f))) ≤ b*w.2):lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f
/-- 逐点得ProjVarsCond2 (lift φ 𝒲) -/
theorem PosMatSubD.expLen (hw:PosMatSubD φ 𝒲) (h:smSMon φ):ProjVarsCond2 (lift φ 𝒲) where
  mono S T H := hw.liftIff _ fun w hm f => by
    obtain ⟨f', hf⟩ := exInrInl (H.mul (MesEquiv.reflA w.1.f)) f
    exact (h.rkBd hf).trans (hw.matLeLift h T hm f')
  add X _ F G := hw.liftIff _ fun w hm f => by
    have:cjA f (kronMapEqTr (F+G) w.1.f) = cjA f (kronMapEqTr F w.1.f)+cjA f (kronMapEqTr G w.1.f) :=
      funext fun x => by simp [cjA, kronMapEqTr, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (mat26 t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.matLeLift h (mat26 F) hm f, hw.matLeLift h (mat26 G) hm f]
  zero X _ := by
    refine le_antisymm (hw.liftIff _ fun w hm f => ?_) ?_
    · have:cjA f (kronMapEqTr (0:(V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [cjA, kronMapEqTr]
      exact le_trans (le_of_eq (congrArg (fun t => φ (mat26 t)) this)) (by simp [h.zero])
    · simpa using (h.valNonneg3 _).trans (hw.matLeLift h _ hw.one 0)
/-- 双向比较得lift φ 𝒲 1=1 -/
theorem PosMatSubD.liftEqOne (hw:PosMatSubD φ 𝒲) (h:smSMon φ):lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.liftIff _ fun w hm f => by simpa using hw.small h 1 (MesEquiv.reflA _) hm f) ?_
  have := hw.matLeLift h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.logBd2 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t:J → Unit × Unit, (∏ j, 1:K)*(1*1)) ≠ 0
  simp
/-- 以乘w.2的积约束提升 -/
theorem PosMatSubD.liftBd8 (hw:PosMatSubD φ 𝒲) (h:smSMon φ) {w} (hm:w ∈ 𝒲) (U:TensObj K (V ⊕ J)) :
    lift φ 𝒲 (w.1*U) ≤ w.2*lift φ 𝒲 (1*U) := by
  refine hw.liftIff _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := exInrInl (S := kronMapEqTr (kronMapEqTr w.1.f U.f) w'.1.f)
    (T := kronMapEqTr (kronMapEqTr (1:TensObj K (V ⊕ J)).f U.f) (kronMapEqTr w.1.f w'.1.f))
    (MesEquiv.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _*_*_ = 1*_*(_*_)
      ring) f
  refine (h.rkBd hf).trans ((hw.matLeLift h (1*U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring
/-- 以乘φ T的积约束提升 -/
theorem PosMatSubD.liftBd9 (hw:PosMatSubD φ 𝒲) (h:smSMon φ) (T:TensObj K V) (U:TensObj K (V ⊕ J)) :
    lift φ 𝒲 (mat26 (natEqQ J T.f)*U) ≤ φ T*lift φ 𝒲 (1*U) := by
  refine hw.liftIff _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exInrInl (T := kronMapEqTr (natEqQ J T.f) (kronMapEqTr (1*U).f w.1.f)) (S := kronMapEqTr (kronMapEqTr (natEqQ J T.f) U.f) w.1.f)
    (MesEquiv.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _*_*_ = _*(1*_*_)
      rw [one_mul, mul_assoc]) f
  refine (h.rkBd hf).trans ?_
  rw [sum159, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.matLeLift h _ hm _) (h.valNonneg3 _)
/-- 用提升控制乘φ T的积 -/
theorem PosMatSubD.liftBd12 (hw:PosMatSubD φ 𝒲) (h:smSMon φ) (T:TensObj K V) (U:TensObj K (V ⊕ J)) :
    φ T*lift φ 𝒲 (1*U) ≤ lift φ 𝒲 (mat26 (natEqQ J T.f)*U) := by
  classical
  rcases (h.valNonneg3 T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.expLen h).valNonneg3 _
  have hT:T.f ≠ 0 := fun e => by
    have:φ T = 0 := (congrArg (fun t => φ (mat26 t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.liftIff _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := exInrInl (S := kronMapEqTr (natEqQ J T.f) (kronMapEqTr (1*U).f w.1.f)) (T := kronMapEqTr (kronMapEqTr (natEqQ J T.f) U.f) w.1.f)
    (MesEquiv.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _*(1*_*_) = _*_*_
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.rkBd hf).trans (hw.matLeLift h (mat26 (natEqQ J T.f)*U) hm f')
  rw [sum159, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simp at this
  exact this
/-- 选取φ满足smSMon -/
theorem PosMatSubD.exExpMat (hw:PosMatSubD φ 𝒲) (h:smSMon φ): ∃ φ':TensObj K (V ⊕ J) → ℝ, smSMon φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T:TensObj K V, φ' (mat26 (natEqQ J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.expLen h).eval2 (hw.liftEqOne h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T:TensObj K V, r = (φ T, 1, 1, mat26 (natEqQ J T.f)) ∨
      r = (1, mat26 (natEqQ J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.liftBd8 h hm U, hw.liftBd12 h T U, hw.liftBd9 h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)
omit [Inhabited V] in
/-- 构造MesEquiv所需映射 -/
theorem elimEquiv {X:Type} [Fintype X] (f:J → X → K) (W:(V ⊕ J → X) → K):MesEquiv (natEqQ J (cjA f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0)*(∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right hvAux), zero_mul]
end APF.SpaceAt
end

/- P.M82827 -/
section
open Finset Filter Topology
namespace APF
variable {V:Type} {X:V → Type}
/-- 定义EuPl -/
abbrev EuPl := EuclideanSpace ℝ (Fin 2)
/-- Flat含d_eq_dist等字段 -/
structure Flat extends TensVal EuPl where
  d_eq_dist: ∀ p q, toTensVal.d p q = dist p q
namespace Flat
variable (F:Flat)
/-- 赋予Flat拓扑结构 -/
instance:TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance
/-- 将F.val化为积 -/
def IsPoslyHomog:Prop := ∀ (x:LabTens EuPl) (t:ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t*F.val x
/-- 用商定义Vleft -/
noncomputable def Vleft {V:Type} [Fintype V] (y:V → EuPl):ℝ :=
  (∫ θ in (0:ℝ)..2*Real.pi, ⨆ v, (y v 0*Real.cos θ+y v 1*Real.sin θ))/2
end Flat
/-- 要求存在F使F.distLeAdd O -/
def Flat2 (O:MemMaxMax):Prop := ∃ F:Flat, F.distLeAdd O
/-- 要求Flat2 MemMaxMax.memUniv -/
abbrev FlatUniv:Prop := Flat2 MemMaxMax.memUniv
/-- 要求频繁满足积条件 -/
def Flat.HasSAdicApproxs (F:Flat) (x:LabTens EuPl) (S:Finset ℕ) (s H c:ℝ):Prop :=
  ∃ᶠ m:ℕ in atTop, ∃ (b:ℕ → ℕ) (y:ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z:ℝ)| ≤ Real.exp (H*m)) ∧
      (∀ z, ∃ n:ℤ, tensPow m x.T z-y p z = p^b p*n) ∧ (y p ≠ 0 → F.val (labT (y p) x.y) ≤ s*m)) ∧
    ∀ z, |(tensPow m x.T z:ℝ)| * Real.exp (c*m) ≤ ∏ p ∈ S, (p:ℝ)^b p
/-- 组合K与closed等结构 -/
structure LiouvilleCertificate where
  K:Set Flat
  closed:IsClosed K
  homogeneous: ∀ G ∈ K, G.IsPoslyHomog
  F:Flat
  mem:F ∈ K
  minimal: ∀ G ∈ K, G.PtwiseLE F.toTensVal → G = F
  liouville: ∀ (L:List (LabTens EuPl)) (δ κ:ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C:ℝ,
    ∀ (x:LabTens EuPl) (N v s H:ℝ) (S:Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.SuppLE N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l+δ) → v ≤ G.val x) →
      F.HasSAdicApproxs x S s H (C*N) → v-κ*N ≤ max s 0
end APF
end

/- P.M87689 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
/-- 取curveSubm为Fin 2×Bool -/
abbrev curveSubm := Fin 2 × Bool
/-- 取DenseD为Fin 2→Fin g -/
abbrev DenseD (g:ℕ) := Fin 2 → Fin g
/-- 定义MesProd -/
abbrev MesProd (g:ℕ) := Fin 2 × Fin (g+1) × Fin g
/-- 取mvMat为Fin 2×Bool×Fin g -/
abbrev mvMat (g:ℕ) := Fin 2 × Bool × Fin g
variable {g k:ℕ} {Q:Type}
/-- 由l.1构造succSucc -/
def succSucc (s:DenseD g) (l:curveSubm):MesProd g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)
/-- 由e.1构造lastA -/
def lastA (e:mvMat g):MesProd g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)
/-- 按条件分段定义cutCoord -/
def cutCoord (Q:Type) [DecidableEq Q] (z:curveSubm → Q):ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0
/-- 按条件分段定义eval9 -/
def eval9 (g:ℕ) (Q:Type) [DecidableEq Q] (x:mvMat g → Q):ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0
/-- 用求和定义algMap15 -/
def algMap15 [Fintype Q] [DecidableEq Q] (B:DenseD g → (curveSubm → Q) → ℚ) (x:mvMat g → Q):ℚ :=
  ∑ e:MesProd g → Q, if ∀ p, e (lastA p) = x p then ∏ s, B s fun l => e (succSucc s l) else 0
/-- 用绝对值和定义expInt -/
def expInt (L:Fin 3 → (curveSubm → Q) → ℚ) (k:ℕ) (τ:Fin 3 → ℕ) (z:curveSubm → Fin k → Q):ℚ :=
  ∑ ω:Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0
/-- 用绝对值和定义sumSm2 -/
def sumSm2 (L:Fin 3 → (curveSubm → Q) → ℚ) (k:ℕ) (τ:Fin 3 → ℕ) (M:Finset (Fin k)) (z:curveSubm → Fin k → Q):ℚ :=
  ∑ ω:Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0
/-- 由DenseD构造GeneratorsH -/
abbrev GeneratorsH (g k:ℕ) := DenseD g → Fin 3 → Fin (k+1)
/-- 由algMap15构造elimEqMat -/
def elimEqMat [Fintype Q] [DecidableEq Q] (L:Fin 3 → (curveSubm → Q) → ℚ) (τ:GeneratorsH g k):(mvMat g → Fin k → Q) → ℚ :=
  algMap15 fun s => expInt L k fun c => τ s c
/-- 用条件集定义comapBd -/
def comapBd (g k j A A':ℕ):Finset (Fin j → GeneratorsH g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c:ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2:ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1:ℕ) < A'}
/-- 要求ArH含和及even -/
structure ArH [Fintype Q] [DecidableEq Q] (L:Fin 3 → (curveSubm → Q) → ℚ) (e b:ℝ):Prop where
  sum:L 0+L 1+L 2 = cutCoord Q
  even: ∀ z, ∃ n:ℤ, L 2 z = 2*n
  small: ∑ z, |(L 1 z:ℝ)| ≤ e
  le_one:e ≤ 1
  one_le:1 ≤ b
  first: ∑ z, |(L 0 z:ℝ)| ≤ b
  last: ∑ z, |(L 2 z:ℝ)| ≤ b
/-- 用和定义withLp3 -/
noncomputable def withLp3 (s:DenseD g):EuPl := WithLp.toLp 2 fun i => -1+(2*(s i:ℝ)+1)/g
/-- 用和定义withLp2 -/
noncomputable def withLp2 (e:MesProd g):EuPl :=
  WithLp.toLp 2 fun i => if i = e.1 then -1+2*(e.2.1:ℝ)/g else -1+(2*(e.2.2:ℝ)+1)/g
/-- 取TendstoSum为Fin 2→Fin (4*m+1) -/
abbrev TendstoSum (m:ℕ) := Fin 2 → Fin (4*m+1)
/-- 用差定义withLp -/
noncomputable def withLp {m:ℕ} (p:TendstoSum m):EuPl := WithLp.toLp 2 fun i => (p i:ℝ)/m-2
/-- 按条件分段定义distBd6 -/
def distBd6 (m:ℕ) (a b:Bool):TendstoSum m := fun i => if ![a, b] i then Fin.last _ else 0
/-- 组合TendstoSum数据得到target -/
def target {m:ℕ} (α:DenseD (2*m)) (l:curveSubm):TendstoSum m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i+2*m else α i) else α i+m, by have := (α i).2; split_ifs <;> omega⟩
/-- 定义elimCenterInv -/
def elimCenterInv {m:ℕ} (e:mvMat (2*m)):TendstoSum m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3*m else m) else e.2.2+m, by have := e.2.2.2; split_ifs <;> omega⟩
/-- 取oneLeVal为(s i).divNat -/
def oneLeVal {a h:ℕ} (s:DenseD (a*h)):DenseD a := fun i => (s i).divNat
/-- 由e.1构造exTop -/
def exTop {a h:ℕ} (e:mvMat (a*h)):mvMat a := (e.1, e.2.1, e.2.2.divNat)
/-- 用距离控制d p q -/
def DistDist {m:ℕ} (d:TendstoSum m → TendstoSum m → ℝ):Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (distBd6 m a b, distBd6 m (!a) (!b))) → d p q ≤ dist (withLp p) (withLp q)
/-- 用和定义distBd61 -/
def distBd61 {m:ℕ} (d:TendstoSum m → TendstoSum m → ℝ):ℝ :=
  d (distBd6 m true true) (distBd6 m false false)+d (distBd6 m true false) (distBd6 m false true)
end GridNetworks
end APF
end

/- P.M65961 -/
section
open Finset
namespace APF.GridNetworks.DivRev
/-- 由WithLp.toLp构造mvPEqEval -/
noncomputable def mvPEqEval (i:Fin 2) (x y:ℝ):EuPl := WithLp.toLp 2 fun j => if j = i then x else y
/-- 分类得|mvPEqEval i x y j|≤2 -/
theorem divNatLe (i:Fin 2) {x y:ℝ} (hx: |x| ≤ 2) (hy: |y| ≤ 2) (j:Fin 2): |mvPEqEval i x y j| ≤ 2 := by
  simp only [mvPEqEval]
  split_ifs <;> assumption
/-- 由mvPEqEval推得finCases2 -/
theorem finCases2 (i:Fin 2) (x x' y:ℝ) :
    |mvPEqEval i x y 0-mvPEqEval i x' y 0| + |mvPEqEval i x y 1-mvPEqEval i x' y 1| = |x-x'| := by
  fin_cases i <;> simp [mvPEqEval]
/-- 分类求dist的值 -/
theorem distEqPow (i:Fin 2) (x y x' y':ℝ) :
    dist (mvPEqEval i x y) (mvPEqEval i x' y') = √((x-x')^2+(y-y')^2) := by
  fin_cases i <;> simp [mvPEqEval, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]
/-- 用距离控制两项之差 -/
theorem subLeDist33 (i:Fin 2) (x y x' y':ℝ): |x-x'| ≤ dist (mvPEqEval i x y) (mvPEqEval i x' y') := by
  rw [distEqPow]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
/-- 用两项之差控制距离 -/
theorem distLeAdd17 (i:Fin 2) (x y x' y':ℝ):dist (mvPEqEval i x y) (mvPEqEval i x' y') ≤ |x-x'| + |y-y'| := by
  rw [distEqPow, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x-x')) (abs_nonneg (y-y'))]
/-- 用x'控制距离 -/
theorem distLePow57 (i:Fin 2) {x x':ℝ} (y y':ℝ) (hx:1/2 ≤ |x-x'|) :
    dist (mvPEqEval i x y) (mvPEqEval i x' y') ≤ |x-x'| + (y-y')^2 := by
  rw [distEqPow, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y-y'), sq_nonneg ((y-y')^2)]
variable {g m h:ℕ}
/-- 取divNatA为-1+2*(n:ℝ)/g -/
noncomputable def divNatA (g n:ℕ):ℝ := -1+2*(n:ℝ)/g
/-- 取mid为-1+(2*(n:ℝ)+1)/g -/
noncomputable def mid (g n:ℕ):ℝ := -1+(2*(n:ℝ)+1)/g
/-- 由单调性得|divNatA g n|≤2 -/
theorem divLeLeZeroLeTwoLe {n:ℕ} (hn:n ≤ g): |divNatA g n| ≤ 2 := by
  have h0:0 ≤ 2*(n:ℝ)/g := by positivity
  have h1:2*(n:ℝ)/g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [divNatA, abs_le]
  constructor <;> linarith
/-- 线性组合得|mid g n|≤2 -/
theorem midBd2 (n:Fin g): |mid g n| ≤ 2 := by
  have h0:0 ≤ (2*(n:ℝ)+1)/g := by positivity
  have h1:(2*(n:ℝ)+1)/g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have:(n:ℝ)+1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith
/-- 环化简得mid g n-divNatA g n=1/g -/
theorem midE4 (g n:ℕ):mid g n-divNatA g n = 1/g := by
  rw [mid, divNatA]; ring
/-- 推出mid g n-divNatA g (n+1)=-(1/g) -/
theorem mid5 (g n:ℕ):mid g n-divNatA g (n+1) = -(1/g) := by
  rw [mid, divNatA]; push_cast; ring
/-- 推出divNatA (2*m*h) (a*h)=a/m-1 -/
theorem mulEqSub9 (hh:0 < h) (a:ℕ):divNatA (2*m*h) (a*h) = a/m-1 := by
  have:(h:ℝ) ≠ 0 := by positivity
  rw [divNatA]; push_cast
  rcases eq_or_ne (m:ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring
/-- 清分母证差属于Set.Icc -/
theorem midIcc (n:Fin (2*m*h)) :
    mid (2*m*h) n-((n.divNat:ℕ)/m-1) ∈ Set.Icc (0:ℝ) (1/m) := by
  have hg:0 < 2*m*h := n.pos
  have hh:0 < h := Nat.pos_of_mul_pos_left hg
  have hm:(0:ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh':(0:ℝ) < h := by exact_mod_cast hh
  have hn:(n:ℝ) = h*(n.divNat:ℕ)+(n % h:ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk:((n % h:ℕ):ℝ)+1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e:mid (2*m*h) n-((n.divNat:ℕ)/m-1) = (2*(n % h:ℕ)+1)/(2*m*h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith
/-- 按条件分段定义toExt2 -/
def toExt2 (i:Fin 2) (x r:Fin g):DenseD g := fun j => if j = i then x else r
/-- 按定义得toExt2 i x r i=x -/
@[simp] theorem toExtEqX (i:Fin 2) (x r:Fin g):toExt2 i x r i = x := ite_eq_left rfl
/-- 分类得toExt2 i x r i.rev=r -/
@[simp] theorem toExtEqR (i:Fin 2) (x r:Fin g):toExt2 i x r i.rev = r := by
  fin_cases i <;> rfl
/-- 逐点，把oneLeVal化为toExt2 -/
theorem toExtE {a:ℕ} (i:Fin 2) (x r:Fin (a*h)):oneLeVal (toExt2 i x r) = toExt2 i x.divNat r.divNat := by
  funext j
  simp only [oneLeVal, toExt2]
  split_ifs <;> rfl
/-- 逐点，把求和化为二重和 -/
theorem sumEqExt (i:Fin 2) (f:DenseD g → ℝ): ∑ s, f s = ∑ r, ∑ x, f (toExt2 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => toExt2 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl
/-- 分类，把withLp3 s化为mvPEqEval -/
theorem midE6 (s:DenseD g) (i:Fin 2):withLp3 s = mvPEqEval i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl
/-- 把withLp2 e化为mvPEqEval -/
theorem mid13 (e:MesProd g):withLp2 e = mvPEqEval e.1 (divNatA g e.2.1) (mid g e.2.2) := rfl
/-- 分情形，把withLp2化为mvPEqEval -/
theorem midE3 (s:DenseD g) (i:Fin 2) (b:Bool) :
    withLp2 (succSucc s (i, b)) = mvPEqEval i (divNatA g (if b then s i+1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl
/-- 推出|withLp3 s j|≤2 -/
theorem addBdLe (s:DenseD g) (j:Fin 2): |withLp3 s j| ≤ 2 := midBd2 (s j)
/-- 推出|withLp2 e j|≤2 -/
theorem isLeBdLe (e:MesProd g) (j:Fin 2): |withLp2 e j| ≤ 2 :=
  divNatLe _ (divLeLeZeroLeTwoLe (Nat.lt_succ_iff.1 e.2.1.2)) (midBd2 _) j
/-- 分类，把withLp化为mvPEqEval -/
theorem targetEqLp (α:DenseD (2*m)) (i:Fin 2) (b:Bool):withLp (target α (i, b)) =
    mvPEqEval i ((α i:ℕ)/m-1+if b then 1 else -1) ((α i.rev:ℕ)/m-1) := by
  have hm:(m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLp, target, mvPEqEval] <;> field_simp <;> ring
/-- 分类，把withLp化为mvPEqEval -/
theorem subE118 (e:mvMat (2*m)) :
    withLp (elimCenterInv e) = mvPEqEval e.1 (if e.2.1 then 1 else -1) ((e.2.2:ℕ)/m-1) := by
  have hm:(m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [withLp, elimCenterInv, mvPEqEval] <;> field_simp <;> ring
/-- 分情形，把withLp2化为mvPEqEval -/
theorem mid10 (e:mvMat g):withLp2 (lastA e) = mvPEqEval e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg:(g:ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [mid13]
  cases b
  · simp [lastA, divNatA]
  · simp only [lastA, divNatA, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num
/-- 用1/m控制距离 -/
theorem distBd137 (e:mvMat (2*m*h)):dist (withLp2 (lastA e)) (withLp (elimCenterInv (exTop e))) ≤ 1/m := by
  have hvAux := midIcc e.2.2
  have hExTopEqNat:withLp (elimCenterInv (exTop e)) = mvPEqEval e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat:ℕ)/m-1) :=
    subE118 _
  rw [mid10, hExTopEqNat]
  refine (distLeAdd17 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg hvAux.1]
  exact hvAux.2
/-- 用2/m控制两项之差 -/
theorem distTgt (s:DenseD (2*m*h)) (l:curveSubm) :
    |dist (withLp3 s) (withLp (target (oneLeVal s) l))-1| ≤ 2/m := by
  obtain ⟨i, b⟩ := l
  have hu := midIcc (s i)
  have hvAux := midIcc (s i.rev)
  rw [midE6 s i, targetEqLp]
  simp only [oneLeVal]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat:ℕ):ℝ)/m-1 = a at *
  generalize (((s i.rev).divNat:ℕ):ℝ)/m-1 = β at *
  have hb: |(if b then 1 else -1:ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1:ℝ) = σ at *
  have h1 := subLeDist33 i x y (a+σ) β
  have h2 := distLeAdd17 i x y (a+σ) β
  have h3: |(|x-(a+σ)| - 1)| ≤ x-a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a+σ-x-σ = -(x-a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg hvAux.1] at h2
  rw [abs_le] at h3 ⊢
  have h4:(2:ℝ)/m = 1/m+1/m := by ring
  constructor <;> linarith [hu.1, hu.2, hvAux.1, hvAux.2]
/-- 用积控制1/m-1/m^2 -/
theorem powLeDist7 (hm:2 ≤ m) (i:Fin 2) (b:Bool) (a:Fin (2*m)) (r:Fin (2*m*h)) :
    1/m-1/m^2 ≤ (if b then 1 else -1:ℝ) *
      (dist (mvPEqEval i (divNatA (2*m*h) (a*h)) (mid (2*m*h) r)) (withLp (target (toExt2 i a r.divNat) (i, b))) -
        dist (mvPEqEval i (divNatA (2*m*h) ((a+1)*h)) (mid (2*m*h) r))
          (withLp (target (toExt2 i a r.divNat) (i, b)))) := by
  have hh:0 < h := Nat.pos_of_mul_pos_left r.pos
  have hvAux := midIcc r
  have hm0:(0:ℝ) ≤ 1/m := by positivity
  have hm2Aux:(1:ℝ)/m ≤ 1/2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [targetEqLp, mulEqSub9 hh, mulEqSub9 hh, toExtEqX, toExtEqR, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat:ℕ):ℝ)/m-1 = β at *
  generalize ((a:ℕ):ℝ)/m = x
  generalize (1:ℝ)/m = μ at *
  have hsq:(y-β)^2 ≤ μ^2 := pow_le_pow_left₀ hvAux.1 hvAux.2 2
  cases b
  · have e₁: |x-1-(x-1 + -1)| = 1 := by norm_num
    have e₂: |x+μ-1-(x-1 + -1)| = 1+μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := distLePow57 i y β ((by norm_num      : (1:ℝ)/2 ≤ 1).trans e₁.ge)
    have h₂ := subLeDist33 i (x+μ-1) y (x-1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁: |x-1-(x-1+1)| = 1 := by norm_num
    have e₂: |x+μ-1-(x-1+1)| = 1-μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := subLeDist33 i (x-1) y (x-1 +    1) β
    have h₂ := distLePow57 i y β ((by linarith     : (1:ℝ)/2 ≤ 1-μ).trans e₂.ge)
    simp only [ite_true]
    linarith
end APF.GridNetworks.DivRev
end

/- P.M69735 -/
section
open Finset
namespace APF
namespace GridNetworks.AlgA
variable {k:ℕ} {Q:Type} (L:Fin 3 → (curveSubm → Q) → ℚ)
/-- 用连乘定义matNeAbs -/
def matNeAbs (w:Fin k → Fin 3) (z:curveSubm → Fin k → Q):ℚ := ∏ i, L (w i) fun l => z l i
/-- 由sum_apply推得expInt2 -/
theorem expInt2 (τ:Fin 3 → ℕ) :
    expInt L k τ = ∑ w:Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then matNeAbs L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl
/-- 逐点得Fin 3,matNeAbs L w -/
theorem cutCoord3 [DecidableEq Q] (h:L 0+L 1+L 2 = cutCoord Q) :
    cutCoord (Fin k → Q) = ∑ w:Fin k → Fin 3, matNeAbs L w := by
  funext z
  have hsum: ∀ y, ∑ c, L c y = cutCoord Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, matNeAbs]
  rw [← Fintype.prod_sum fun (i:Fin k) c => L c fun l => z l i]
  simp only [hsum, cutCoord, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩
/-- 把绝对值和化为连乘 -/
theorem sum121 [Fintype Q] (w:Fin k → Fin 3) :
    ∑ z, |(matNeAbs L w z:ℝ)| = ∏ i, ∑ z, |(L (w i) z:ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z:ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [matNeAbs, Rat.cast_prod, abs_prod]
  rfl
/-- 要求i'<i -/
def UnivFilter4 (w:Fin k → Fin 3) (M:Finset (Fin k)):Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i
/-- 选取M满足UnivFilter4 -/
theorem exSuccLtCard (w:Fin k → Fin 3) {μ:ℕ} (hμ:μ ≤ #{i | w i = 0}): ∃ M, #M = μ ∧ UnivFilter4 w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [UnivFilter4]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have hNeA:(({i | w i = 0}:Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, hminAux⟩ := exists_min_image _ id hNeA
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha hminAux
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (hminAux i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩
/-- 反证得M=M' -/
theorem UnivFilter4.isomorphicA {w:Fin k → Fin 3} {M M':Finset (Fin k)} (h:UnivFilter4 w M) (h':UnivFilter4 w M')
    (hc: #M = #M'):M = M' := by
  by_contra hNeA
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs:M ⊆ M' => hNeA (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs:M' ⊆ M => hNeA (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)
/-- 逐项，将expInt展开为有限和 -/
theorem powsetCardId (τ:Fin 3 → ℕ) {μ:ℕ} (hμ:μ ≤ τ 0) (z) :
    expInt L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i)*sumSm2 L k τ M z := by
  simp only [sumSm2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := exSuccLtCard w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' hNeA
      rw [ite_eq_right fun H => hNeA (UnivFilter4.isomorphicA H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm
/-- 逐项证z换成z'不改变sumSm2 -/
theorem algEq (τ:Fin 3 → ℕ) (M:Finset (Fin k)) {z z':curveSubm → Fin k → Q}
    (h: ∀ l, ∀ i ∉ M, z l i = z' l i):sumSm2 L k τ M z = sumSm2 L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]
end GridNetworks.AlgA
end APF
end

/- P.M75689 -/
section
open Finset
namespace APF
namespace GridNetworks
namespace AddLeMulLe
/-- 定义surjIffVal -/
noncomputable def surjIffVal (p:ℤ × ℤ):EuPl := !₂[((p.1:ℝ)+p.2)/2, ((p.1:ℝ)-p.2)/2]
/-- 用外延性证surjIffVal为单射 -/
theorem inj44:Function.Injective surjIffVal := by
  intro p q hpq
  have h₀:((p.1:ℝ)+p.2)/2 = ((q.1:ℝ)+q.2)/2 := congrArg (fun z:EuPl => z 0) hpq
  have h₁:((p.1:ℝ)-p.2)/2 = ((q.1:ℝ)-q.2)/2 := congrArg (fun z:EuPl => z 1) hpq
  have e₁:(p.1:ℝ) = q.1 := by linarith
  have e₂:(p.2:ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)
/-- 由同余性求dist的值 -/
theorem distEqPow9 (p q:ℤ × ℤ) :
    dist (surjIffVal p) (surjIffVal q) = √((((p.1:ℝ)-q.1)^2+((p.2:ℝ)-q.2)^2)/2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [surjIffVal, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
/-- 以平方根项估计距离 -/
theorem distLeAdd37 (p q:ℤ × ℤ) :
    dist (surjIffVal p) (surjIffVal q) ≤ √2/2*((|p.1-q.1| + |p.2-q.2| : ℤ):ℝ) := by
  push_cast
  rw [distEqPow9, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1:ℝ)-q.1), ← sq_abs ((p.2:ℝ)-q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1:ℝ)-q.1)) (abs_nonneg ((p.2:ℝ)-q.2))]
/-- 用m控制距离 -/
theorem distLeM {p q:ℤ × ℤ} {m:ℤ} (h₁: |p.1-q.1| ≤ m) (h₂: |p.2-q.2| ≤ m) :
    dist (surjIffVal p) (surjIffVal q) ≤ m := by
  have h₁': |(p.1:ℝ)-q.1| ≤ m := by exact_mod_cast h₁
  have h₂': |(p.2:ℝ)-q.2| ≤ m := by exact_mod_cast h₂
  have hm:(0:ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [distEqPow9, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]
/-- 转换数域，将dist值化为m -/
theorem distEqM {p q:ℤ × ℤ} {m:ℕ} (h₁: |p.1-q.1| = m) (h₂: |p.2-q.2| = m) :
    dist (surjIffVal p) (surjIffVal q) = m := by
  have h₁': |(p.1:ℝ)-q.1| = m := by exact_mod_cast h₁
  have h₂': |(p.2:ℝ)-q.2| = m := by exact_mod_cast h₂
  rw [distEqPow9, ← sq_abs ((p.1:ℝ)-q.1), ← sq_abs ((p.2:ℝ)-q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]
/-- 取evalEqUniv为(t+2*s)/(2*h) -/
def evalEqUniv (h s:ℕ) (t:ℤ):ℤ := (t+2*s)/(2*h)
variable {h s:ℕ}
/-- 比较evalEqUniv在t和t'处 -/
theorem edivLeEdivLe (hh:0 < h) {t t':ℤ} (httAux:t ≤ t'):evalEqUniv h s t ≤ evalEqUniv h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)
/-- 推出m≤evalEqUniv h s t -/
theorem mBd11 (hh:0 < h) {t m:ℤ} (hm:2*(m*h) ≤ t):m ≤ evalEqUniv h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])
/-- 整数运算得evalEqUniv h s t≤m -/
theorem mBd6 (hs:s < h) {t m:ℤ} (hm:t ≤ 2*(m*h)):evalEqUniv h s t ≤ m := by
  have hs':(s:ℤ) < h := by exact_mod_cast hs
  have hh:(0:ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))
/-- 逐项证绝对值和为一 -/
theorem rangeEqOne4 (hh:0 < h) (t:ℤ): ∑ s ∈ range h, |evalEqUniv h s t-evalEqUniv h s (t+2)| = 1 := by
  have hstepA (s:ℕ): |evalEqUniv h s t-evalEqUniv h s (t+2)| = evalEqUniv h (s+1) t-evalEqUniv h s t := by
    have e:evalEqUniv h s (t+2) = evalEqUniv h (s+1) t := by
      unfold evalEqUniv
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (edivLeEdivLe hh (by omega))), e]
  have hlast:evalEqUniv h h t = evalEqUniv h 0 t+1 := by
    have := Int.add_mul_ediv_right t 1 (show (2*h:ℤ) ≠ 0 by positivity)
    simpa [evalEqUniv] using this
  rw [sum_congr rfl fun s _ => hstepA s, sum_range_sub fun s => evalEqUniv h s t, hlast, add_sub_cancel_left]
/-- 由evalEqUniv构造box -/
def box (h s:ℕ) (p:ℤ × ℤ):ℤ × ℤ := (evalEqUniv h s p.1, evalEqUniv h s p.2)
/-- 要求q=(p.1+2,p.2)∨q=(p.1,p.2+2) -/
def MatIsSymmCases (p q:ℤ × ℤ):Prop := q = (p.1+2, p.2) ∨ q = (p.1, p.2+2)
/-- 分情形时用√2/2控制和式 -/
theorem MatIsSymmCases.distLeLam2 (hh:0 < h) {p q:ℤ × ℤ} (hpq:MatIsSymmCases p q) :
    ∑ s ∈ range h, dist (surjIffVal (box h s p)) (surjIffVal (box h s q)) ≤ √2/2 := by
  have hCutEqMin: ∑ s ∈ range h, (|(box h s p).1-(box h s q).1| + |(box h s p).2-(box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using rangeEqOne4 hh _
  refine (sum_le_sum fun s _ => distLeAdd37 _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, hCutEqMin, Int.cast_one, mul_one]
/-- 选取s满足有界条件 -/
theorem logBd8 (hh:0 < h) {W:Type} [Fintype W] (p q:W → ℤ × ℤ)
    (hpq: ∀ w, MatIsSymmCases (p w) (q w) ∨ MatIsSymmCases (q w) (p w)) (load:W → ℝ) (hl: ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w*dist (surjIffVal (box h s (p w))) (surjIffVal (box h s (q w))) ≤ √2/(2*h) * ∑ w, load w := by
  have spanUniv_33 (w:W): ∑ s ∈ range h, dist (surjIffVal (box h s (p w))) (surjIffVal (box h s (q w))) ≤ √2/2 := by
    rcases hpq w with hw | hw
    · exact hw.distLeLam2 hh
    · simpa only [dist_comm] using hw.distLeLam2 hh
  have hh':(h:ℝ) ≠ 0 := by positivity
  have hsum: ∑ s ∈ range h, ∑ w, load w*dist (surjIffVal (box h s (p w))) (surjIffVal (box h s (q w))) ≤
      ∑ _s ∈ range h, √2/(2*h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (surjIffVal (box h s (p w))) (surjIffVal (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w*(√2/2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (spanUniv_33 w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩
end AddLeMulLe
end GridNetworks
end APF
end

/- P.M49778 -/
section
open Finset
namespace APF
namespace GridNetworks
namespace AddLeMulLe
variable {g κ h s:ℕ}
/-- 用和定义toFunInvFun -/
def toFunInvFun (e:MesProd g):ℤ × ℤ :=
  (2*(e.2.1:ℕ)+2*(e.2.2:ℕ)+1,
    if e.1 = 0 then 2*(e.2.1:ℕ)-2*(e.2.2:ℕ)-1 else 2*(e.2.2:ℕ)+1-2*(e.2.1:ℕ))
/-- 用和定义algMap -/
def algMap (e:mvMat κ):ℤ × ℤ :=
  ((if e.2.1 then κ else 0:ℕ)+(e.2.2:ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0:ℕ)-(e.2.2:ℕ)-1 else (e.2.2:ℕ)-(if e.2.1 then κ else 0:ℕ))
/-- 由Icc构造framePre -/
def framePre (κ:ℕ):Finset (ℤ × ℤ) := Icc (-(2*κ), -(2*κ)) (2*κ, 2*κ)
/-- 化简证属于framePre的判据 -/
theorem frameIffMul {p:ℤ × ℤ} :
    p ∈ framePre κ ↔ (-(2*κ) ≤ p.1 ∧ -(2*κ) ≤ p.2) ∧ p.1 ≤ 2*κ ∧ p.2 ≤ 2*κ := by
  simp only [framePre, mem_Icc, Prod.le_def]
/-- 用4*κ控制距离 -/
theorem distLeMul40 {p q:ℤ × ℤ} (hp:p ∈ framePre κ) (hq:q ∈ framePre κ) :
    dist (surjIffVal p) (surjIffVal q) ≤ 4*κ := by
  rw [frameIffMul] at hp hq
  have := distLeM (p := p) (q := q) (m := 4*κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this
/-- 分类得algMap e∈framePre κ -/
theorem framePreMem (e:mvMat κ):algMap e ∈ framePre κ := by
  have := e.2.2.2
  simp only [frameIffMul, algMap]
  split_ifs <;> omega
/-- 整数运算，将dist值化为κ -/
theorem dist46 (i:Fin 2) (j:Fin κ):dist (surjIffVal (algMap (i, true, j))) (surjIffVal (algMap (i, false, j))) = κ := by
  refine distEqM ?_ ?_
  · simp [algMap]
  · simp only [algMap, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega
/-- 分类证box属于framePre κ -/
theorem boxPre (hs:s < h) (e:MesProd (κ*h)):box h s (toFunInvFun e) ∈ framePre κ := by
  have hh:0 < h := by omega
  have ha:((e.2.1:ℕ):ℤ) < κ*h+1 := by exact_mod_cast e.2.1.2
  have hb:((e.2.2:ℕ):ℤ) < κ*h := by exact_mod_cast e.2.2.2
  have e₁:(-(2*κ):ℤ)*h = -(2*(κ*h)) := by ring
  have e₂:(2*κ:ℤ)*h = 2*(κ*h) := by ring
  rw [frameIffMul]
  refine ⟨⟨mBd11 hh ?_, mBd11 hh ?_⟩, mBd6 hs ?_, mBd6 hs ?_⟩ <;> simp only [toFunInvFun, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega
/-- 改写得|evalEqUniv h s t-m|≤1 -/
theorem addOneAbsLe (hs:s < h) {t m:ℤ} (h₁:2*(m*h) ≤ t) (h₂:t ≤ 2*(m*h+h)) :
    |evalEqUniv h s t-m| ≤ 1 := by
  have hlowAux:m ≤ evalEqUniv h s t := mBd11 (by omega) h₁
  have hupAux:evalEqUniv h s t ≤ m+1 := mBd6 hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)
/-- 分类证距离不超过一 -/
theorem distLeOne2 (hs:s < h) (e:mvMat (κ*h)) :
    dist (surjIffVal (box h s (toFunInvFun (lastA e)))) (surjIffVal (algMap (exTop e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh:0 < h := by omega
  have hlowAux:((j/h:ℕ):ℤ)*h ≤ (j:ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have hupAux:((j:ℕ):ℤ) < (j/h:ℕ)*h+h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, dir13, hbase⟩: ∃ a:ℤ,
      toFunInvFun (lastA (i, c, j)) = (2*(a*h)+2*(j:ℕ)+1,
        if i = 0 then 2*(a*h)-2*(j:ℕ)-1 else 2*(j:ℕ)+1-2*(a*h)) ∧
      algMap (exTop (i, c, j)) = (a+(j/h:ℕ), if i = 0 then a-(j/h:ℕ)-1 else (j/h:ℕ)-a) :=
    ⟨(if c then κ else 0:ℕ), by cases c <;> simp [toFunInvFun, lastA], rfl⟩
  have := distLeM (p := box h s (toFunInvFun (lastA (i, c, j)))) (q := algMap (exTop (i, c, j))) (m := 1)
    (addOneAbsLe hs ?_ ?_) (addOneAbsLe hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [dir13, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith
end AddLeMulLe
end GridNetworks
end APF
end
