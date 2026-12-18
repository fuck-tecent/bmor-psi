import Conjectures.Goldbach.AlreadRationalRadical.MassPreservingMaps

/-! 用联合秩测度的积分控制两个滤过的半径平方差，比较各自的阶梯截面。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M65838 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 逐项，把积分化为积 -/
theorem intEqIoc {f:ℝ → ℝ} {δ:ℝ} (hδ:0 < δ) {r:ℕ} (hf: ∀ a, f a = f (δ * ⌈a/δ⌉))
    (low: ∀ a ≤ -(r*δ), f a = 0) (high: ∀ a > r*δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r:ℤ)) r, f (i*δ) := by
  have mem: ∀ (i:ℤ) a, a ∈ Ioc ((i-1)*δ) (i*δ) ↔ ⌈a/δ⌉ = i := fun i a => by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ, mem_Ioc]
  have split:f = fun a => ∑ i ∈ Finset.Ioc (-(r:ℤ)) r,
      (Ioc ((i-1)*δ) (i*δ)).indicator (fun _ => f (i*δ)) a := by
    funext a
    simp only [indicator_apply, mem, Finset.sum_ite_eq, Finset.mem_Ioc]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rcases not_and_or.1 h with h | h
      · refine low a ?_
        have := Int.ceil_le.1 (not_lt.1 h)
        rw [div_le_iff₀ hδ] at this
        simpa using this
      · refine high a ?_
        have := Int.lt_ceil.1 (not_le.1 h)
        rw [lt_div_iff₀ hδ] at this
        simpa using this
  rw [split, integral_finsetSum _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc, ← split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 选取R使LowS x R -/
theorem exHxStep {x:L2F L} (hx:(range x.step).Finite): ∃ R:ℝ≥0, LowS x R := by
  have hx':(x.step '' univ).Finite := by rwa [image_univ]
  obtain ⟨b, -, hminAux⟩ := Set.Finite.exists_minimalFor' x.step univ hx' univ_nonempty
  obtain ⟨c, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ hx' univ_nonempty
  have hb:x.step b = ⊥ := by
    refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
    rcases le_total b a with h | h
    exacts [hminAux trivial (x.anti h), x.anti h]
  have hc:x.step c = ⊤ := by
    refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
    rcases le_total c a with h | h
    exacts [x.anti h, hmax trivial (x.anti h)]
  refine ⟨⟨|b| + |c|, by positivity⟩, fun a ha => top_le_iff.1 (hc ▸ x.anti ?_),
    fun a ha => le_bot_iff.1 (hb ▸ x.anti ?_)⟩
  · change a ≤ -(|b| + |c|) at ha
    linarith [neg_abs_le c, abs_nonneg b]
  · change |b| + |c| < a at ha
    linarith [le_abs_self b, abs_nonneg c]
/-- 证明x.step a可积 -/
theorem intgGtStep3 {x:L2F L} (hx:(range x.step).Finite) (χ:L → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) :
    Integrable fun a => χ (x.step a) := by
  classical
  obtain ⟨R, hR⟩ := exHxStep hx
  have split:(fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset,
      (x.step ⁻¹' {S} ∩ Icc (-(R:ℝ)) R).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a)]
    · by_cases ha:a ∈ Icc (-(R:ℝ)) R
      · rw [indicator_of_mem (by exact ⟨rfl, ha⟩)]
      · have hn:a ∉ x.step ⁻¹' {x.step a} ∩ Icc (-(R:ℝ)) R := fun h => ha h.2
        rw [indicator_of_notMem hn]
        rcases not_and_or.1 ha with h | h
        · rw [hR.low a (not_le.1 h).le, h₁]
        · rw [hR.high a (not_le.1 h), h₀]
    · intro S _ hS
      apply indicator_of_notMem
      exact fun h => hS h.1.symm
    · simp
  rw [split]
  refine integrable_finsetSum _ fun S _ => IntegrableOn.integrable_indicator
    (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne) ?_
  exact (ordConnected_singleton.preimage_anti x.anti).measurableSet.inter measurableSet_Icc
/-- 把mom1化为和 -/
theorem addE (x y:L2F L):(APF.RMA.box x y).mom1 = x.mom1+y.mom1 := by
  rw [mom1, mes9, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrableGt_2 x y) (intgGtMes2 x y), ← mes7, ← mes6]
/-- 把real化为rel -/
theorem mesEqRel2 (x y:L2F L) (a:ℝ) :
    (rankMeas x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := by
  have h := measureReal_union (μ := rankMeas x y) (s₁ := Ici a ×ˢ Iio a) (s₂ := Ici a ×ˢ Ici a)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, mesEqStep2, jointIci] at h
  rw [rel, h, add_sub_cancel_right]
/-- 由ofReal_max推得maxEqRel -/
theorem maxEqRel (x y:L2F L) :
    ∫ p, max (p.1-p.2) 0 ∂rankMeas x y = ∫ a, rel (x.step a) (y.step a) := by
  have hs:MeasurableSet {q:(ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)
  have h₁ := Measure.prod_apply (μ := rankMeas x y) (ν := volume) hs
  have h₂ := Measure.prod_apply_symm (μ := rankMeas x y) (ν := volume) hs
  have e₁: ∀ p:ℝ × ℝ, volume (Prod.mk p ⁻¹' {q:(ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (max (p.1-p.2) 0) := fun p => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ← Real.volume_Ioc]
    rfl
  have e₂: ∀ a:ℝ, rankMeas x y ((fun p => (p, a)) ⁻¹' {q:(ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (rel (x.step a) (y.step a)) := fun a => by
    rw [← mesEqRel2, ofReal_measureReal]
    congr 1
    ext p
    simp [and_comm]
  have m₁:Antitone fun a => val (x.step a) := fun a b h => strictMonotoneLe (x.anti h)
  have m₂:Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => strictMonotoneLe (inf_le_inf (x.anti h) (y.anti h))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p:ℝ × ℝ => max (p.1-p.2) 0)
      (.of_forall fun p => le_max_right _ _) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (f := fun a => rel (x.step a) (y.step a)) (.of_forall fun a => relNonneg _ _)
      (m₁.measurable.sub m₂.measurable).aestronglyMeasurable]
  simp only [← e₁, ← e₂]
  rw [← h₁, ← h₂]
/-- 环化简，把积分化为积 -/
theorem mesEqRel {x y:L2F L} (h:x.mom1 = y.mom1) :
    ∫ p, |p.1-p.2| ∂rankMeas x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have int:Integrable (fun p:ℝ × ℝ => p.1-p.2) (rankMeas x y) := (integrableGt_2 x y).sub (intgGtMes2 x y)
  have e: ∀ p:ℝ × ℝ, |p.1-p.2| = 2*max (p.1-p.2) 0-(p.1-p.2) := fun p => by
    rcases le_total 0 (p.1-p.2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [e]
  rw [integral_sub (int.pos_part.const_mul 2) int, integral_const_mul, maxEqRel,
    integral_sub (integrableGt_2 x y) (intgGtMes2 x y), ← mes7, ← mes6, h, sub_self, sub_zero]
/-- 线性组合证差同时作上界 -/
theorem distLeMes {x y:L2F L} {R:ℝ} (hx:LowS x R) (hy:LowS y R) :
    dist x y^2 ≤ 2*R * ∫ p, |p.1-p.2| ∂rankMeas x y ∧
      radius y^2-radius x^2 ≤ 2*R * ∫ p, |p.1-p.2| ∂rankMeas x y := by
  have r₁: ∀ᵐ p ∂rankMeas x y, p.1 ∈ Icc (-R) R := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [mapMes]; exact aMemIcc (hx.low _ le_rfl) hx.high)
  have r₂: ∀ᵐ p ∂rankMeas x y, p.2 ∈ Icc (-R) R := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [mapsndMes]; exact aMemIcc (hy.low _ le_rfl) hy.high)
  have int := (((integrableGt_2 x y).sub (intgGtMes2 x y)).abs).const_mul (2*R)
  rw [← integral_const_mul]
  constructor
  · rw [distsub]
    refine integral_mono_ae ((memGtMes x y).sub (memGtMes2 x y)).integrable_sq int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) (abs_nonneg _)
  · rw [powEqInt, powEqInt, ← mapsndMes x y, ← mapMes x y,
      integral_map measurable_snd.aemeasurable (by fun_prop), integral_map measurable_fst.aemeasurable (by fun_prop),
      ← integral_sub (memGtMes2 x y).integrable_sq (memGtMes x y).integrable_sq]
    refine integral_mono_ae ((memGtMes2 x y).integrable_sq.sub (memGtMes x y).integrable_sq) int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    calc p.2^2-p.1^2 = -(p.1+p.2)*(p.1-p.2) := by ring
      _ ≤ |-(p.1+p.2)| * |p.1-p.2| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 2*R * |p.1-p.2| := mul_le_mul_of_nonneg_right
        (abs_le.2 ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩) (abs_nonneg _)
end L2F
end APF
end
end

/- P.M33384 -/
section
open scoped NNReal
noncomputable section
namespace APF.L2F.IsOpp
open RMA
variable {L:Type*} [CRL L] {n n' m m' x z:L2F L} (h:IsOpp n n')
include h
/-- n'换成n不改变半径 -/
theorem amEqSupp:radius n' = radius n := (mat21 h).1
/-- 模型公理中有BindD n n' z -/
theorem evalIffEval (hz:stepCan n n' z):BindD n n' z := h.iffStepComm.1 hz
/-- 双向比较得stepCan n n' z -/
theorem comapHA (hz:0 ≤ cPair z n+cPair z n'):stepCan n n' z := (h.sEqStep z).2 (le_antisymm (h.matNonpos z) hz)
/-- 推出cPair z n'=-cPair z n -/
theorem mat61 (hz:stepCan n n' z):cPair z n' = -cPair z n := eq_neg_of_add_eq_zero_right (h.evalIffEval hz)
/-- 改写证配对将box分解为和 -/
theorem mat151 (hx:stepCan n n' x) (hz:stepCan n n' z) (t:ℝ≥0) :
    cPair z (APF.RMA.box x (t • n)) = cPair z x+t*cPair z n := by
  rw [(h.smul t).matBd (h.smulStepH hx t) (h.smulStepH hz t), matE2]
/-- 验证APF.RMA.box满足IsOpp -/
theorem box (hm:IsOpp m m') (h₁:stepCan n n' m) (h₂:stepCan n n' m'):IsOpp (APF.RMA.box m n) (APF.RMA.box m' n') :=
  (matHnEq h hm (h.evalIffEval h₁) (h.evalIffEval h₂)).1
/-- 验证APF.RMA.box满足stepCan -/
theorem boxHz (hm:IsOpp m m') (h₁:stepCan n n' m) (h₂:stepCan n n' m') (hz:stepCan n n' z)
    (hz':stepCan m m' z):stepCan (APF.RMA.box m n) (APF.RMA.box m' n') z :=
  (h.box hm h₁ h₂).iffStepComm.2 ((matHnEq h hm (h.evalIffEval h₁) (h.evalIffEval h₂)).2 z (h.evalIffEval hz) (hm.evalIffEval hz'))
end APF.L2F.IsOpp
end
end

/- P.M95519 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA
variable {L:Type*} [CRL L]
/-- 用差定义evRange -/
private def evRange (s a:ℝ):ℝ := (if a ≤ s then 1 else 0)-if a ≤ 0 then 1 else 0
/-- 逐点，把evRange s化为差 -/
private theorem iocE (s:ℝ):evRange s = fun a => (Ioc 0 s).indicator 1 a-(Ioc s 0).indicator 1 a := by
  funext a
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 分类，把绝对值化为和 -/
private theorem ioc6 (s a:ℝ): |evRange s a| = (Ioc 0 s).indicator 1 a+(Ioc s 0).indicator 1 a := by
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 点与超平面中indicator可积 -/
private theorem intgIoc (a b:ℝ):Integrable ((Ioc a b).indicator (1:ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
/-- 将积分化为max (b-a) 0 -/
private theorem ioiEqLog (a b:ℝ): ∫ t, (Ioc a b).indicator (1:ℝ → ℝ) t = max (b-a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]
/-- 改写证evRange s可积 -/
private theorem intg8 (s:ℝ):Integrable (evRange s) := by
  rw [iocE]; exact (intgIoc _ _).sub (intgIoc _ _)
/-- 改写得∫ a,evRange s a=s -/
private theorem ioiEqPow (s:ℝ): ∫ a, evRange s a = s := by
  rw [iocE, integral_sub (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]
/-- 化简得∫ a,|evRange s a|=|s| -/
private theorem int6 (s:ℝ): ∫ a, |evRange s a| = |s| := by
  simp only [ioc6]
  rw [integral_add (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
/-- 化简证evRange可积 -/
private theorem intgGtProd (x y:L2F L) :
    Integrable (fun q:(ℝ × ℝ) × ℝ => evRange q.1.1 q.2*q.1.2) ((rankMeas x y).prod volume) := by
  have measGt:Measurable fun q:(ℝ × ℝ) × ℝ => evRange q.1.1 q.2*q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measGt.aestronglyMeasurable).2 ⟨.of_forall fun p => (intg8 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, int6]
  simpa only [abs_mul] using (intgGtMes4 x y).abs
/-- 分类，将差展开为积分 -/
private theorem stepEqInt (x y:L2F L) (a:ℝ) :
    cPair (ofLatEl (x.step a)) y-(if a ≤ 0 then y.mom1 else 0) = ∫ p, evRange p.1 a*p.2 ∂rankMeas x y := by
  have int:Integrable (fun p:ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (rankMeas x y) :=
    ((intgGtMes2 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [matEqMes2, mes6 x y]
  split_ifs with h
  · rw [← integral_sub int (intgGtMes2 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h])
/-- 化简证函数可积 -/
theorem intgGtStep2 (x y:L2F L) :
    Integrable fun a => cPair (ofLatEl (x.step a)) y-if a ≤ 0 then y.mom1 else 0 := by
  simp only [stepEqInt]
  exact (intgGtProd x y).integral_prod_right
/-- 将cPair x y展开为积分 -/
theorem integrableEqStep (x y:L2F L):cPair x y = ∫ a, (cPair (ofLatEl (x.step a)) y-if a ≤ 0 then y.mom1 else 0) := by
  simp only [stepEqInt]
  rw [← integral_integral_swap (intgGtProd x y), lowE]
  simp only [integral_mul_const, ioiEqPow]
/-- 证明S⊓x.step a可积 -/
theorem intgGtStep (S:L) (x:L2F L) :
    Integrable fun a => val (S ⊓ x.step a)-if a ≤ 0 then val S else 0 := by
  simpa only [mat29, matIdEq, inf_comm S] using intgGtStep2 x (ofLatEl S)
/-- 以交的值计算配对 -/
theorem stepE3 (S:L) (x:L2F L) :
    cPair (ofLatEl S) x = ∫ a, (val (S ⊓ x.step a)-if a ≤ 0 then val S else 0) := by
  simpa only [mat29, matIdEq, inf_comm S, matE x] using integrableEqStep x (ofLatEl S)
/-- 将幂写作RLat.rkDist值 -/
theorem dist19 (S T:L):dist (ofLatEl S) (ofLatEl T)^2 = RLat.rkDist S T := by
  rw [intIoi, pow5, pow5, mat29, RLat.add27]
/-- 由mem_iInter推得tendstoGtStep -/
theorem tendstoGtStep (x:L2F L) (a:ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.rankMes) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a+1, by simp, measure_ne_top _ _⟩
  have e: ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg:Tendsto (fun b:ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← rankstep, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg
/-- 由subE3推得tendstoGtStep3 -/
theorem tendstoGtStep3 (x:L2F L) (a:ℝ) :
    Tendsto (fun b => ofLatEl (x.step b)) (𝓝[<] a) (𝓝 (ofLatEl (x.step a))) := by
  have lim:Tendsto (fun b => √(val (x.step b)-val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendstoGtStep x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← RLat.subE3 (x.anti (le_of_lt hb)), RLat.supInfCommEq, ← dist19, Real.sqrt_sq dist_nonneg]
/-- 反证得f a=0 -/
private theorem valEqZero727 {f:ℝ → ℝ} (ae:f =ᵐ[volume] 0) {a:ℝ} (cont:Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNeA
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNeA b hb) ae
  simp [hl.not_ge] at this
/-- 逐点证配对将box分解为和 -/
theorem mat373 {V y z:L2F L} (h:cPair V (APF.RMA.box y z) = cPair V y+cPair V z) (a:ℝ) :
    cPair (ofLatEl (V.step a)) (APF.RMA.box y z) = cPair (ofLatEl (V.step a)) y+cPair (ofLatEl (V.step a)) z := by
  obtain ⟨matLst, cplx14⟩: ∃ matLst:L2F L → ℝ → ℝ,
      ∀ w b, matLst w b = cPair (ofLatEl (V.step b)) w-if b ≤ 0 then w.mom1 else 0 := ⟨_, fun _ _ => rfl⟩
  have int: ∀ w, Integrable (matLst w) := fun w => funext (cplx14 w) ▸ intgGtStep2 V w
  have eq: ∀ w, ∫ b, matLst w b = cPair V w := fun w => by simp only [cplx14, ← integrableEqStep]
  have split: ∀ b, matLst (APF.RMA.box y z) b-(matLst y b+matLst z b) =
      cPair (ofLatEl (V.step b)) (APF.RMA.box y z)-(cPair (ofLatEl (V.step b)) y+cPair (ofLatEl (V.step b)) z) := fun b => by
    simp only [cplx14, addE]
    split_ifs <;> ring
  have revA:Integrable fun b => matLst y b+matLst z b := (int y).add (int z)
  have zero: ∫ b, (matLst (APF.RMA.box y z) b-(matLst y b+matLst z b)) = 0 := by
    rw [integral_sub (int _) revA, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have hIntegrableEqInt:Integrable fun b => matLst (APF.RMA.box y z) b-(matLst y b+matLst z b) := (int _).sub revA
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (matBd _ y z)).trans_eq (split b).symm) hIntegrableEqInt).1 zero
  have cont: ∀ w:L2F L, Tendsto (fun b => cPair (ofLatEl (V.step b)) w) (𝓝[<] a) (𝓝 (cPair (ofLatEl (V.step a)) w)) :=
    fun w => ((contGtMat.comp (Continuous.prodMk_left w)).tendsto _).comp (tendstoGtStep3 V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (valEqZero727 ae ((cont _).sub ((cont y).add (cont z))))
end L2F
end APF
end
end

/- P.M47387 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 要求组合top与bot等条件 -/
structure TopBotSupInfSubtype {L:Type*} [CRL L] (𝒟:Set L):Prop where
  top: ⊤ ∈ 𝒟
  bot: ⊥ ∈ 𝒟
  sup: ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf: ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim: ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, RLat.rkDist a b < ε) → a ∈ 𝒟
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 把real化为rel -/
theorem mesEqReal (x y:L2F L) (a b:ℝ) :
    (rankMeas x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := rankMeas x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, mesEqStep2, jointIci] at h
  rw [rel, h, add_sub_cancel_right]
/-- 用dist x y^2控制乘r^2的积 -/
theorem relLeDist (x y:L2F L) (a:ℝ) {r:ℝ} (hr:0 < r) :
    r^2*rel (x.step a) (y.step (a-r)) ≤ dist x y^2 := by
  have int:Integrable (fun p:ℝ × ℝ => (p.1-p.2)^2) (rankMeas x y) :=
    ((memGtMes x y).sub (memGtMes2 x y)).integrable_sq
  rw [← mesEqReal, distsub]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r^2))
  have h₁:a ≤ p.1 := hp.1
  have h₂:p.2 < a-r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2
/-- 选取b控制val (x.step b) -/
theorem stepStrictBd2 (x:L2F L) (a:ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a)+ε := by
  have dir:Directed (· ≥ ·) fun b:Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have ballContinuousAt := CRL.isGLBGt dir
  rw [iInf_subtype'', ← x.left a] at ballContinuousAt
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end L2F
namespace TopBotSupInfSubtype
open RMA RLat L2F
variable {L:Type*} [CRL L] {𝒟:Set L} (h:TopBotSupInfSubtype 𝒟)
include h
/-- 线性组合得⨆ i,a i∈𝒟 -/
theorem limSupMem {ι:Type*} {a:ι → L} (ha: ∀ i, a i ∈ 𝒟): ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CRL.supStrictBd a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [supInfCommEq, subE3 (Finset.sup_le fun i _ => le_iSup a i)]
  linarith
/-- 线性组合得⨅ i,a i∈𝒟 -/
theorem limInfMem {ι:Type*} {a:ι → L} (ha: ∀ i, a i ∈ 𝒟): ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CRL.infLtAdd a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [subE3 (Finset.le_inf fun i _ => iInf_le a i)]
  linarith
/-- 分类证阶梯值属于𝒟 -/
theorem stepEqBot (t:ℝ):(0:L2F L).step t ∈ 𝒟 := by
  rw [L2F.stepEqBot]
  split_ifs
  exacts [h.top, h.bot]
/-- 分情形得(c•x).step t∈𝒟 -/
theorem stepBd (c:ℝ≥0) {x:L2F L} (hx: ∀ t, x.step t ∈ 𝒟) (t:ℝ):(c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3]; exact h.stepEqBot t
  · rw [L2F.stepBd hc]; exact hx _
/-- 推出(APF.RMA.box x y).step t∈𝒟 -/
theorem stepEqIcc {x y:L2F L} (hx: ∀ t, x.step t ∈ 𝒟) (hy: ∀ t, y.step t ∈ 𝒟) (t:ℝ) :
    (APF.RMA.box x y).step t ∈ 𝒟 := by
  rw [L2F.stepEqIcc, ← iInf_subtype'']
  exact h.limInfMem fun c => h.limSupMem fun a => h.inf _ (hx _) _ (hy _)
/-- 线性组合证条件集闭 -/
theorem isClAuxL:IsClosed {y:L2F L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, hvAux⟩ := stepStrictBd2 y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩: ∃ r > 0, b = t-r-r := ⟨(t-b)/2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε/4)) (by positivity)
  have hsq:dist y z^2 < r^2*(ε/4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁:rel (y.step t) (z.step (t-r)) < ε/4 :=
    lt_of_mul_lt_mul_left ((relLeDist y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂:rel (z.step (t-r)) (y.step (t-r-r)) < ε/4 :=
    lt_of_mul_lt_mul_left ((relLeDist z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃:rel (y.step (t-r-r)) (y.step t) < ε/2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t-r), hz _, ?_⟩
  rw [rel2]
  linarith [relBd2 (z.step (t-r)) (y.step (t-r-r)) (y.step t)]
end TopBotSupInfSubtype
end APF
end
end

/- P.M20347 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA
variable {L:Type*} [CRL L]
/-- 反证得p.1≤p.2 -/
theorem nullIciLe {x y:L2F L} (h: ∀ a, x.step a ≤ y.step a): ∀ᵐ p ∂rankMeas x y, p.1 ≤ p.2 := by
  have null: ∀ a:ℚ, ∀ᵐ p ∂rankMeas x y, p ∉ Ici (a:ℝ) ×ˢ univ \ Ici (a:ℝ) ×ˢ Ici (a:ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      mesEqStep2, jointIci, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩
/-- 双向比较得x.rankMes=y.rankMes -/
theorem intEqIffLeGtEq {x y:L2F L} (h: ∀ a, x.step a ≤ y.step a) (hm:y.mom1 ≤ x.mom1):x.rankMes = y.rankMes := by
  have eq:(fun p:ℝ × ℝ => p.1) =ᵐ[rankMeas x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrableGt_2 x y) (intgGtMes2 x y) (nullIciLe h)]
    refine le_antisymm (integral_mono_ae (integrableGt_2 x y) (intgGtMes2 x y) (nullIciLe h)) ?_
    rwa [← mes7, ← mes6]
  rw [← mapMes x y, ← mapsndMes x y]
  exact Measure.map_congr eq
/-- 用z.step c控制阶梯值 -/
theorem stepBd5 {x y z:L2F L} (h: ∀ a b, x.step a ⊓ y.step b ≤ z.step (a+b)) (c:ℝ) :
    (APF.RMA.box x y).step c ≤ z.step c := by
  rw [stepEqIcc, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c'-a)
/-- 将z.rankMes化为和 -/
theorem add180 {x y z:L2F L} (h: ∀ a b, x.step a ⊓ y.step b ≤ z.step (a+b))
    (hm:z.mom1 ≤ x.mom1+y.mom1):z.rankMes = (rankMeas x y).map fun p => p.1+p.2 := by
  rw [← mes9, intEqIffLeGtEq (stepBd5 h) (by rwa [addE])]
end L2F
end APF
end
end

/- P.M69934 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.FMS
open RMA
universe u
variable {R:Type} [CommRing R]
section Isometric
variable {M N:FMS.{u} R} (φ:M.toSMS.Hom N.toSMS) {ι:Type} [Fintype ι]
/-- 改写证作用保持rkDist -/
theorem appSub (h: ∀ A:M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (A B:M.Sub ι) :
    RLat.rkDist (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RLat.rkDist A B := by
  change rank (M := N) (φ.app ι A ⊔ φ.app ι B)-rank (M := N) (φ.app ι A ⊓ φ.app ι B) = rank (A ⊔ B)-rank (A ⊓ B)
  rw [← φ.appE3, ← φ.appE, h, h]
/-- 改写证φ.app ι为单射 -/
theorem appInj (h: ∀ A:M.Sub ι, rank (M := N) (φ.app ι A) = rank A):Function.Injective (φ.app ι) :=
  fun A B e => RLat.aEqB5 (L := M.Sub ι) (by rw [← appSub φ h, e, RLat.valEqZero30])
/-- 将φ.app化为上确界 -/
theorem app14 {J:Type} [Fintype J] (A:J → M.Sub ι) :
    φ.app ι (⨆ i, A i:M.Sub ι) = (⨆ i, φ.app ι (A i):N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.appEqSup _ A
/-- 改写得φ.app ι A=ψ.app ι A -/
theorem appSub3 {ψ:M.toSMS.Hom N.toSMS} {𝒰:Set (M.Sub Unit)} (hgen:M.genCl 𝒰 ι = Set.univ)
    (hφ: ∀ A:M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (hψ: ∀ A:M.Sub ι, rank (M := N) (ψ.app ι A) = rank A)
    (h: ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A:M.Sub ι):φ.app ι A = ψ.app ι A := by
  refine RLat.aEqB5 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε/2) (half_pos hε)
  have triA := RLat.relBd4 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [appSub φ hφ, φ.app15 h hB, appSub ψ hψ, RLat.supInfCommEq B] at triA
  linarith
variable (h: ∀ A:M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
/-- 将cPair值化为cPair x y -/
theorem mat20 (x y:M.F):cPair (mapF φ h x) (mapF φ h y) = cPair x y := mat120 (isoCone φ h) (coneEqZero φ h) x y
/-- 推出(mapF φ h x).mom1=x.mom1 -/
theorem coneE5 (x:M.F):(mapF φ h x).mom1 = x.mom1 := L2F.msSndEq _ _ _ x
/-- 用L2F.IsOpp x y刻画L2F.IsOpp -/
theorem coneIff {x y:M.F}:L2F.IsOpp (mapF φ h x) (mapF φ h y) ↔ L2F.IsOpp x y := by
  rw [L2F.IsOpp, L2F.IsOpp, ← coneE, ← coneEqZero φ h, (isoCone φ h).injective.eq_iff]
/-- 改写传递L2F.stepCan条件 -/
theorem cone4 {n n' x:M.F} (o:L2F.IsOpp n n') (k:L2F.stepCan n n' x) :
    L2F.stepCan (mapF φ h n) (mapF φ h n') (mapF φ h x) := by
  rw [((coneIff φ h).2 o).sEqStep, mat20, mat20]
  exact (o.sEqStep x).1 k
/-- 选取x使mapF φ h x=y -/
theorem coneEqY {y:N.F} (hy: ∀ a, y.step a ∈ Set.range (φ.app Unit)): ∃ x:M.F, mapF φ h x = y := by
  choose s hs using hy
  have inj := appInj φ h
  have mono:Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti:Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.appE, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have evalBd: ∀ A B:M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A)-val (L := N.Sub Unit) (φ.app Unit B) ≤ 1*(val A-val B) :=
    fun A B _ => by simp only [subCardEq, h, one_mul, le_refl]
  have hStep7: ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, subCardEq, subCardEq, h]
  have matEqRange:APF.totalRank (M.Sub Unit) = APF.totalRank (N.Sub Unit) := by
    rw [APF.totalRank, APF.totalRank, subCardEq, subCardEq, ← h, φ.appEqTop]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2F.ext (funext hs)⟩
  · have:Nonempty (Set.Iio a) := ⟨⟨a-1, by simp⟩⟩
    have dir:Directed (· ≥ ·) fun b:Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CRL.directedSupEq (L' := N.Sub Unit) mono evalBd dir]
    simp only [hs]
  · rw [CRL.monotoneDirectedEq (L' := N.Sub Unit) mono evalBd anti.directed_le, φ.appEqTop]
    simp only [hs]
    exact y.top
  · rw [CRL.directedSupEq (L' := N.Sub Unit) mono evalBd anti.directed_ge, φ.appEqBot]
    simp only [hs]
    exact y.bot
  · simpa only [hStep7] using y.integrableOn_Ioi_mul_val
  · simpa only [hStep7, matEqRange] using y.integrableOn_Iio_mul_sub_val
end Isometric
section Gen
variable (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)) {ι:Type} [hι:Fintype ι]
/-- 按定义证作用保持秩 -/
theorem genApp (A:(M.gen 𝒰).Sub ι):rank (M := M) ((M.gen3 𝒰).app ι A) = rank A := rfl
/-- 分情形证属于值域的判据 -/
theorem rangeIff4 {A:M.Sub ι}:A ∈ Set.range ((M.gen3 𝒰).app ι) ↔ A ∈ M.genCl 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst:Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
/-- 改写得A∈M.genCl 𝒰 ι -/
theorem aMem11 {A:M.Sub ι} (h:SMS.GeneratedBy 𝒰 ι A):A ∈ M.genCl 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [RLat.valEqZero30]⟩
variable {M 𝒰}
/-- 选取A满足SMS.GeneratedBy -/
theorem smsEqB {N:FMS.{u} R} (φ:M.toSMS.Hom N.toSMS) {𝒱:Set (M.Sub Unit)} {𝒰:Set (N.Sub Unit)}
    (h: ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B:N.Sub ι} (hB:SMS.GeneratedBy 𝒰 ι B) :
    ∃ A, SMS.GeneratedBy 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.appEqBot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.appE A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.appE3 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.app_map t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.app_comap t A⟩
/-- 按定义，把genCl化为Set.univ -/
theorem genEqUniv {𝒱:Set ((M.gen 𝒰).Sub Unit)} (h: ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.gen3 𝒰).app Unit V = U) :
    (M.gen 𝒰).genCl 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.rangeIff4 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := smsEqB (M.gen3 𝒰) h hB
  exact ⟨B', hB', by rwa [appSub _ (M.genApp 𝒰)] at d⟩
end Gen
end APF.FMS
end
end

/- P.M80717 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 证明几乎处处相等 -/
private theorem stepEqVolume (x:L2F L):(fun a => val (x.step a)-if a ≤ 0 then totalRank L else 0) =ᵐ[volume]
    fun a => val (x.step a)-if a < 0 then totalRank L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
/-- 证明x.step a可积 -/
theorem intgGtStep5 (x:L2F L):Integrable fun a => val (x.step a)-if a < 0 then totalRank L else 0 := by
  refine Integrable.congr ?_ (stepEqVolume x)
  simpa only [top_inf_eq, totalRank] using intgGtStep ⊤ x
/-- 将x.mom1展开为积分 -/
theorem stepE7 (x:L2F L):x.mom1 = ∫ a, (val (x.step a)-if a < 0 then totalRank L else 0) := by
  rw [← integral_congr_ae (stepEqVolume x)]
  simpa only [top_inf_eq, totalRank, topEqConst, matEqMul, one_mul] using stepE3 ⊤ x
/-- 改写得x.mom1≤y.mom1 -/
theorem mesAeLe {x y:L2F L} (h: ∀ a, x.step a ≤ y.step a):x.mom1 ≤ y.mom1 := by
  rw [mes7 x y, mes6 x y]
  exact integral_mono_ae (integrableGt_2 x y) (intgGtMes2 x y) (nullIciLe h)
/-- 分类证函数可积 -/
theorem intgGtRel2 (x y:L2F L):Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁:Antitone fun a => val (x.step a) := fun a b h => strictMonotoneLe (x.anti h)
  have m₂:Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => strictMonotoneLe (inf_le_inf (x.anti h) (y.anti h))
  refine ((intgGtStep5 x).abs.add (intgGtStep5 y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (relNonneg _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := relBd3 (le_top:x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a)-totalRank L)
    rw [rel, totalRank] at *
    linarith [abs_nonneg (val (x.step a)-val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), padicNonneg (x.step a ⊓ y.step a)]
/-- 用dist x y控制积分 -/
theorem relLeDist3 (hm:totalRank L = 1) (x y:L2F L): ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have:IsProbabilityMeasure (rankMeas x y) := isProbabilityMeasure_iff_real.2 (by rw [mesId5, hm])
  have mem:MemLp (fun p:ℝ × ℝ => p.1-p.2) 2 (rankMeas x y) := (memGtMes x y).sub (memGtMes2 x y)
  have var := ProbabilityTheory.variance_nonneg (fun p:ℝ × ℝ => |p.1-p.2|) (rankMeas x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p:ℝ × ℝ => |p.1-p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← distsub] at var
  rw [← maxEqRel]
  calc ∫ p, max (p.1-p.2) 0 ∂rankMeas x y ≤ ∫ p, |p.1-p.2| ∂rankMeas x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)
/-- 用外延性证val点态连续 -/
theorem contAtGtStep (x:L2F L) {a:ℝ} (ha:x.rankMes {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendstoGtStep x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.rankMes) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a+1, by simp, measure_ne_top _ _⟩
  have e: ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a+1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim':Tendsto (fun r => val (x.step a)-x.rankMes.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← rankstep, ← rankstep, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using strictMonotoneLe (x.anti (le_of_lt hr))
/-- 改写证极限为零 -/
theorem tendstoGtStep6 (y:L2F L):Tendsto (fun n:ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti:Antitone fun n:ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := RLat.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact padicNonneg _⟩
  have bot:b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, CRL.val_bot] at lim
/-- 用ge_of_tendsto推出IsL2Fil -/
theorem stepGt4 {L':Type*} [CRL L'] {κ:Type*} [Fintype κ] {f:(κ → L) → L'} (mono:Monotone f)
    (top:f ⊤ = ⊤) (bot:f ⊥ = ⊥)
    (short: ∀ U V, V ≤ U → val (f U)-val (f V) ≤ ∑ i, (val (U i)-val (V i))) (y:κ → L2F L) :
    IsL2Fil fun a => f fun i => (y i).step a := by
  have anti:Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have measGt:Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => strictMonotoneLe (anti h)
  have high: ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, CRL.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low: ∀ a, totalRank L'-val (f fun i => (y i).step a) ≤ ∑ i, (totalRank L-val ((y i).step a)) := fun a => by
    simpa only [top, totalRank, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => aEqB3 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    CRL.aEqTop ?_, CRL.aEqBot ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendstoGtStep (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := strictMonotoneLe (iInf₂_le (f := fun b (_:b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendstoGtStep4 (y i)).const_sub (totalRank L)).const_sub (totalRank L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), strictMonotoneLe (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => tendstoGtStep6 (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (strictMonotoneLe (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOn_Ioi_mul_val)
      (measurable_id.mul measGt).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (padicNonneg _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOn_Iio_mul_sub_val).neg
      (measurable_id.mul (measGt.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (leTopNonnegLe _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))
end L2F
end APF
end
end

/- P.M82246 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MsCompl
variable {L:Type*} [CRL L]
section FilterLam
variable {ρ:Measure ℝ} [IsFiniteMeasure ρ]
/-- 构造tendstoGtReal5的见证 -/
private theorem tendstoGtReal5 {s:ℕ → Set ℝ} (hs: ∀ n, MeasurableSet (s n)) (anti:Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)
/-- 由mem_iInter推得tendstoGtReal -/
theorem tendstoGtReal (a:ℝ) :
    Tendsto (fun n:ℕ => ρ.real (Ici (a-1/(n+1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e: ⋂ n:ℕ, Ici (a-1/(n+1)) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_forall_pos_le_add fun ε hε => ?_, fun h n => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
  rw [← e]
  refine tendstoGtReal5 (fun _ => measurableSet_Ici) fun m n h => Ici_subset_Ici.2 ?_
  exact sub_le_sub_left (Nat.one_div_le_one_div h) a
/-- 改写证极限为零 -/
theorem tendstoGtReal2:Tendsto (fun n:ℕ => ρ.real (Ici (n:ℝ))) atTop (𝓝 0) := by
  have e: ⋂ n:ℕ, Ici (n:ℝ) = ∅ := eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hn.not_ge (mem_iInter.1 ht n)
  have := tendstoGtReal5 (ρ := ρ) (s := fun n:ℕ => Ici (n:ℝ)) (fun _ => measurableSet_Ici)
    fun m n h => Ici_subset_Ici.2 (Nat.cast_le.2 h)
  rwa [e, measureReal_empty] at this
/-- 由mem_Ici推得tendstoGtReal3 -/
theorem tendstoGtReal3:Tendsto (fun n:ℕ => ρ.real (Ici (-n:ℝ))) atTop (𝓝 (ρ.real univ)) := by
  have e: ⋃ n:ℕ, Ici (-n:ℝ) = univ := eq_univ_of_forall fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  rw [← e]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop fun m n h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h)))
/-- 用外延性证ρ.real可积 -/
private theorem intOnGtReal {f:ℝ → ℝ} (hf:Measurable f) (h:MemLp f 2 ρ) :
    IntegrableOn (fun t => t*ρ.real {a | t ≤ f a}) (Ioi 0) := by
  have anti:Antitone fun t => ρ.real {a | t ≤ f a} :=
    fun s t hst => measureReal_mono fun a ha => le_trans hst ha
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  have pos:Measurable fun a => max (f a) 0 := hf.max measurable_const
  have matBd44 := lintegral_rpow_eq_lintegral_meas_le_mul ρ (f := fun a => max (f a) 0)
    (ae_of_all _ fun a => le_max_right _ 0) pos.aemeasurable two_pos
  have fin: ∫⁻ a, ENNReal.ofReal (max (f a) 0^(2:ℝ)) ∂ρ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_) h.integrable_sq.lintegral_lt_top
    rw [Real.rpow_two, ← sq_abs (f a)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  rw [matBd44] at fin
  have powLeAck := ENNReal.lt_top_of_mul_ne_top_right fin.ne (by simp)
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (le_of_lt ht) measureReal_nonneg)]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) powLeAck
  have e:{a | t ≤ max (f a) 0} = {a | t ≤ f a} := by
    ext a
    simp [(mem_Ioi.1 ht).not_ge]
  rw [e, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
end FilterLam
/-- 由单调性得IsL2Fil s -/
theorem antitoneAnti {s:ℝ → L} (anti:Antitone s) (ρ:Measure ℝ) [IsFiniteMeasure ρ]
    (hρ:MemLp (fun a:ℝ => a) 2 ρ) (hvAux: ∀ a, val (s a) = ρ.real (Ici a)) (hm:totalRank L = ρ.real univ) :
    IsL2Fil s := by
  have hvalAux:Antitone fun a => val (s a) := fun a b h => RLat.strictMonotoneLe (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RLat.aEqB3 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    rw [hvAux]
    refine ge_of_tendsto' (tendstoGtReal a) fun n => ?_
    rw [← hvAux]
    exact RLat.strictMonotoneLe (iInf₂_le (a-1/(n+1)) (sub_lt_self a Nat.one_div_pos_of_nat))
  · refine CRL.aEqTop ?_
    rw [hm]
    exact le_of_tendsto' tendstoGtReal3 fun n => (hvAux _).ge.trans (RLat.strictMonotoneLe (le_iSup s _))
  · exact CRL.aEqBot (ge_of_tendsto' (tendstoGtReal2 (ρ := ρ)) fun n =>
      (RLat.strictMonotoneLe (iInf_le s _)).trans (hvAux _).le)
  · simp only [hvAux]
    exact intOnGtReal measurable_id hρ
  · have neg:IntegrableOn (fun t => -t*ρ.real {a | -t ≤ -a}) (Iio 0) := by
      have h := intOnGtReal measurable_neg hρ.neg
      rw [← neg_zero] at h
      exact h.comp_neg_Iio
    refine Integrable.mono' neg (measurable_id.mul (measurable_const.sub hvalAux.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (CRL.leTopNonnegLe _))),
      ← neg_mul, hvAux, hm, ← measureReal_compl measurableSet_Ici, compl_Ici]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun t ht => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact neg_le_neg (mem_Iio.mp ht).le
/-- 用val控制和 -/
theorem addBd207 {A B:L} (h:Disjoint A B) (S:L):val (S ⊓ A)+val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) := by
  have := RLat.addBd41 S A B
  rwa [h.eq_bot, inf_bot_eq, CRL.val_bot, add_zero] at this
/-- 用和刻画S=S⊓A⊔S⊓B -/
theorem cellIff3 {A B:L} (h:Disjoint A B) (S:L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A)+val (S ⊓ B) := by
  have parts:val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A)+val (S ⊓ B) := by
    have := RLat.val_sup_add_val_inf (S ⊓ A) (S ⊓ B)
    rwa [(h.mono inf_le_right inf_le_right).eq_bot, CRL.val_bot, add_zero] at this
  rw [← parts]
  exact ⟨fun e => (congrArg val e).le,
    fun e => (RLat.aEqB3 (sup_le inf_le_left inf_le_left) e).symm⟩
/-- 化简得S⊓T=S⊓T⊓A⊔S⊓T⊓B -/
theorem cellIffBdEq {A B S T:L} (h:Disjoint A B) (hS:S = S ⊓ A ⊔ S ⊓ B) (hT:T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [cellIff3 h] at *
  have hA := RLat.addBd41 A S T
  have hB := RLat.addBd41 B S T
  have sup := (addBd207 h (S ⊔ T)).trans (RLat.strictMonotoneLe inf_le_left)
  have := RLat.val_sup_add_val_inf S T
  simp only [inf_comm A, inf_comm B] at hA hB
  linarith
end APF.MsCompl
end
end

/- P.M57977 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace L2F
open RLat
variable {L:Type*} [CRL L] (hm:totalRank L = 1)
include hm
/-- 用dist x y控制乘(a-b)的积 -/
theorem relLeDist5 (x y:L2F L) {a b:ℝ} (h:b ≤ a) :
    (a-b)*rel (x.step a) (y.step b) ≤ dist x y := by
  have int := intgGtRel2 x y
  calc (a-b)*rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le h, smul_eq_mul]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) int.integrableOn measurableSet_Icc fun c hc =>
          (relBd _ (y.anti hc.1)).trans (relBd3 (x.anti hc.2) _)
    _ ≤ ∫ c, rel (x.step c) (y.step c) := setIntegral_le_integral int (.of_forall fun c => relNonneg _ _)
    _ ≤ dist x y := relLeDist3 hm x y
variable {I:Type*} {l:Filter I} {x:I → L2F L} {y:L2F L} (h:Tendsto x l (𝓝 y))
include h
/-- 化简证极限为零 -/
theorem tendstoGtRel4 {a b:ℝ} (lt:b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have lim:Tendsto (fun i => dist (x i) y/(a-b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a-b)
  refine ⟨squeeze_zero (fun _ => relNonneg _ _) (fun i => ?_) lim,
    squeeze_zero (fun _ => relNonneg _ _) (fun i => ?_) lim⟩
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (relLeDist5 hm _ _ lt.le)
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (dist_comm y (x i) ▸ relLeDist5 hm _ _ lt.le)
/-- 双向比较得val (y.step b)=G b -/
theorem step36 [l.NeBot] {G:ℝ → ℝ} (cont:Continuous G)
    (lim: ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b:ℝ):val (y.step b) = G b := by
  have sub: ∀ U V:L, val U ≤ val V+rel U V := fun U V => by linarith [subEqRel U V, relNonneg V U]
  refine le_antisymm (ge_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_)
    (le_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using ge_of_tendsto' ((lim c).add (tendstoGtRel4 hm h hc).2) fun i => sub _ _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using le_of_tendsto_of_tendsto' (lim c) ((tendstoGtRel4 hm h hc).1.const_add _) fun i => sub _ _
/-- 化简证线性组合证极限为零 -/
theorem tendstoGtStep9 {b:ℝ} (cont:ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => rkDist ((x i).step b) (y.step b)) l (𝓝 0) := by
  have drop: ∀ {a c:ℝ}, c ≤ a → rel (y.step c) (y.step a) = val (y.step c)-val (y.step a) := fun le => by
    rw [rel, inf_eq_right.2 (y.anti le)]
  simp only [rel2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  · obtain ⟨c, opTgt, lt⟩ := (((cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio b))).exists
    filter_upwards [(tendstoGtRel4 hm h lt).1.eventually_lt_const (sub_pos.2 opTgt)] with i hi
    linarith [relBd2 ((x i).step b) (y.step c) (y.step b), drop (le_of_lt lt)]
  · obtain ⟨c, opTgt, lt⟩ := (((cont.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi b))).exists
    filter_upwards [(tendstoGtRel4 hm h lt).2.eventually_lt_const (sub_pos.2 opTgt)] with i hi
    linarith [relBd2 (y.step b) (y.step c) ((x i).step b), drop (le_of_lt lt)]
end L2F
end APF
end
end

/- P.M77897 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA
variable {L:Type*} [CRL L]
/-- 用阶梯值控制交 -/
theorem stepBd3 (x y:L2F L) (a b:ℝ):x.step a ⊓ y.step b ≤ (APF.RMA.box x y).step (a+b) := by
  rw [stepEqIcc]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))
/-- 逐点得x=y -/
theorem xEqY5 {x y:L2F L} (h: ∀ a, x.step a ≤ y.step a) (hm:y.mom1 ≤ x.mom1):x = y := by
  apply APF.L2F.ext; funext a
  exact RLat.aEqB3 (h a) (by rw [← rankstep, ← rankstep, intEqIffLeGtEq h hm])
/-- 改写得(APF.RMA.box x y)=z -/
theorem zId6 {x y z:L2F L} (h: ∀ a b, x.step a ⊓ y.step b ≤ z.step (a+b))
    (hm:z.mom1 ≤ x.mom1+y.mom1):(APF.RMA.box x y) = z :=
  xEqY5 (stepBd5 h) (by rwa [addE])
/-- 把box嵌套改为右结合 -/
theorem zAddEq {x y z:L2F L} (hd: ∀ (s:Finset ℝ) (c t:ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c-a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c-a) ⊓ z.step t) :
    (APF.RMA.box (APF.RMA.box x y) z) = (APF.RMA.box x (APF.RMA.box y z)) := by
  refine zId6 (fun s t => ?_) (by simp only [addE, add_assoc, le_refl])
  rw [(APF.RMA.box x (APF.RMA.box y z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁:(APF.RMA.box x y).step s ≤ ⨆ u:Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c-t-a) := by
    rw [stepEqIcc]
    refine iInf₂_le_of_le (c-t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CRL.infLeInfLeftBdEq (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := stepBd3 y z (c-t-a) t
  have h₃ := stepBd3 x (APF.RMA.box y z) a (c-t-a+t)
  rw [show a+(c-t-a+t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃
/-- 改写证极限为零 -/
theorem tendstoGtStep12 (y:L2F L):Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CRL.tendstoGtTop6 y.anti
  rwa [y.bot, CRL.val_bot] at this
/-- 由单调性得IsL2Fil s -/
theorem antitoneAnti2 {L' J:Type*} [CRL L'] [Fintype J] (y:J → L2F L') {s:ℝ → L} (anti:Antitone s)
    (inc: ∀ a b, a ≤ b → val (s a)-val (s b) ≤ ∑ j, (val ((y j).step a)-val ((y j).step b)))
    (hi: ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo: ∀ a, totalRank L-val (s a) ≤ ∑ j, (totalRank L'-val ((y j).step a))):IsL2Fil s := by
  have hvAux:Antitone fun a => val (s a) := fun a b h => strictMonotoneLe (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RLat.aEqB3 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim:Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b)-val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendstoGtStep (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := strictMonotoneLe (iInf₂_le (f := fun b (_:b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CRL.aEqTop ?_
    have lim:Tendsto (fun n:ℕ => totalRank L - ∑ j, (totalRank L'-val ((y j).step (-n)))) atTop (𝓝 (totalRank L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendstoGtStep4 (y j)).const_sub (totalRank L')).const_sub (totalRank L)
    refine le_of_tendsto' lim fun n => ?_
    have := strictMonotoneLe (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CRL.aEqBot ?_
    have lim:Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendstoGtStep12 (y j)
    exact ge_of_tendsto' lim fun a => (strictMonotoneLe (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Ioi_mul_val)
      (measurable_id.mul hvAux.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (padicNonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Iio_mul_sub_val).neg
      (measurable_id.mul (measurable_const.sub hvAux.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (leTopNonnegLe _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))
/-- 将x.mom1展开为积分 -/
theorem step16 (x:L2F L):x.mom1 = ∫ a, (val (x.step a)-if a ≤ 0 then totalRank L else 0) := by
  simpa [topEqConst, matEqMul, totalRank] using stepE3 ⊤ x
/-- 改写得|x.mom1|≤radius x -/
theorem sqEqNonnegLe (hm:totalRank L = 1) (x:L2F L): |x.mom1| ≤ radius x := by
  have h := matLeMul (ofLatEl (⊤ : L)) x
  have h₁:radius (ofLatEl (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (valNN _) zero_le_one).1 (by rw [pow5, one_pow]; exact hm)
  rwa [h₁, topEqConst, matEqMul, one_mul, one_mul] at h
end L2F
end APF
end
end

/- P.M96634 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF
end APF
open APF
section
namespace APF.L2F
end APF.L2F
open APF.L2F
open RMA
variable {L:Type*} [CRL L]
/-- 由单调性得PrimesPmin φ -/
theorem APF.L2F.PrimesPmin.lowInt {φ:ℝ → ℝ} (mono:Monotone φ) {C:ℝ} (h: ∀ a, |φ a| ≤ C):PrimesPmin φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩
/-- 构造PrimesPmin所需见证 -/
theorem APF.L2F.mulGt53 (t:ℝ≥0):PrimesPmin fun a => (t:ℝ)*a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩
/-- 逐点证合并两次box运算 -/
theorem APF.L2F.add144 (x V:L2F L) (s t:ℝ≥0):(APF.RMA.box (APF.RMA.box x (s • V)) (t • V)) = (APF.RMA.box x ((s+t) • V)) := by
  have e:((fun a => (t:ℝ)*a)+fun a => (s:ℝ)*a) = fun a => ((s+t:ℝ≥0):ℝ)*a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [boxMidEqL, boxMidEqL x, boxMidEqL x, maxMinEq t (mulGt53 t), maxMinEq s (mulGt53 s),
    add235 _ _ _ _ (e ▸ mulGt53 (s+t)), maxMinEq (s+t) (mulGt53 _)]
  simp only [e]
/-- 逐点比较dist的取值 -/
theorem APF.L2F.distBd249 {φ:ℝ → ℝ} (hφ:PrimesPmin φ) {K:ℝ≥0} (h:Monotone fun a => K*a-φ a) (V x y:L2F L) :
    dist (APF.RMA.box x (K • V)) (APF.RMA.box y (K • V)) ≤ dist (APF.RMA.box x (comp φ hφ V)) (APF.RMA.box y (comp φ hφ V)) := by
  have hρ:PrimesPmin fun a => K*a-φ a := by
    obtain ⟨C, hC⟩ := hφ.rankLePow
    obtain ⟨C', hC'⟩ := (mulGt53 K).rankLePow
    exact ⟨h, C'+C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e:(fun a => K*a-φ a)+φ = fun a => (K:ℝ)*a := by funext a; simp
  have split: ∀ z:L2F L, (APF.RMA.box z (K • V)) = (APF.RMA.box (comp _ hρ V) (APF.RMA.box z (comp φ hφ V))) := fun z => by
    rw [boxMidEqL z (comp φ hφ V), add235 _ _ _ _ (e ▸ mulGt53 K), boxMidEqL z,
      maxMinEq K (mulGt53 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using distBd (comp _ hρ V) _ (comp _ hρ V) _
/-- 用有限和定义ofapplyA -/
def APF.L2F.ofapplyA (s:Finset ℝ) (ρ:ℝ≥0) (a:ℝ):ℝ := ∑ g ∈ s, if g ≤ a then (ρ:ℝ) else 0
/-- 用有限和定义maxMin6 -/
def APF.L2F.maxMin6 (s:Finset ℝ) (ρ:ℝ≥0) (n:ℕ) (a:ℝ):ℝ := ∑ g ∈ s, ρ*max 0 (min 1 (n*(a-g)+1))
variable (s:Finset ℝ) (ρ:ℝ≥0)
/-- 反证证ofapplyA单调 -/
theorem APF.L2F.monotoneApply:Monotone (ofapplyA s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2
/-- 推出|ofapplyA s ρ a|≤s.card*ρ -/
theorem APF.L2F.ofApplyLeCard (a:ℝ): |ofapplyA s ρ a| ≤ s.card*ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ:ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp
/-- 推出PrimesPmin (ofapplyA s ρ) -/
theorem APF.L2F.ofApply4:PrimesPmin (ofapplyA s ρ) := .lowInt (monotoneApply s ρ) (ofApplyLeCard s ρ)
/-- 用ofapplyA控制和 -/
theorem APF.L2F.ofApplyBd {g a:ℝ} (hg:g ∈ s) (h:a < g):ofapplyA s ρ a+ρ ≤ ofapplyA s ρ g := by
  classical
  rw [ofapplyA, ofapplyA, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := monotoneApply (s.erase g) ρ h.le
  simp only [ofapplyA] at this
  linarith
/-- 推出|maxMin6 s ρ n a|≤s.card*ρ -/
theorem APF.L2F.maxMinLeCard (n:ℕ) (a:ℝ): |maxMin6 s ρ n a| ≤ s.card*ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ:ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))
/-- 推出PrimesPmin (maxMin6 s ρ n) -/
theorem APF.L2F.maxMin15 (n:ℕ):PrimesPmin (maxMin6 s ρ n) :=
  .lowInt (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (maxMinLeCard s ρ n)
/-- 分类证函数单调 -/
theorem APF.L2F.monotoneGtCard (n:ℕ):Monotone fun a => ((s.card*(ρ*n):ℝ≥0):ℝ)*a-maxMin6 s ρ n a := by
  intro a b h
  have projZeroLeOne: ∀ u v:ℝ, u ≤ v → max 0 (min 1 v)-max 0 (min 1 u) ≤ v-u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have:maxMin6 s ρ n b-maxMin6 s ρ n a ≤ ∑ _g ∈ s, (ρ:ℝ)*(n*(b-a)) := by
    rw [maxMin6, maxMin6, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((projZeroLeOne _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith
/-- 线性组合核对Tendsto条件 -/
theorem APF.L2F.tendstoGtMaxMin (a:ℝ):Tendsto (fun n => maxMin6 s ρ n a) atTop (𝓝 (ofapplyA s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have:(0:ℝ) ≤ n*(a-g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg:a-g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
/-- 由单调性核对Tendsto条件 -/
theorem APF.L2F.tendstoGtMaxMin2 (V:L2F L) :
    Tendsto (fun n => comp _ (maxMin15 s ρ n) V) atTop (𝓝 (comp _ (ofApply4 s ρ) V)) := by
  have lim:Tendsto (fun n => ∫ a, (maxMin6 s ρ n a-ofapplyA s ρ a)^2 ∂V.rankMes) atTop (𝓝 (∫ _, (0:ℝ) ∂V.rankMes)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2*(s.card*ρ))^2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((maxMin15 s ρ n).mono.measurable.sub (monotoneApply s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [maxMinLeCard s ρ n a, ofApplyLeCard s ρ a])) 2
    · simpa using ((tendstoGtMaxMin s ρ a).sub_const (ofapplyA s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← distEqInt _ _ (maxMin15 s ρ _) (ofApply4 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt
/-- 验证tendstoGtTop90 -/
private theorem Filter.Tendsto.tendstoGtTop90 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {W:ℕ → X}
    {W₀:X} (h:Tendsto W atTop (𝓝 W₀)) (z:X):Tendsto (fun n => (APF.RMA.box z (W n))) atTop (𝓝 (APF.RMA.box z W₀)) :=
  ((contGt.comp (Continuous.prodMk_right z)).tendsto W₀).comp h
/-- 用距离控制下确界 -/
theorem APF.L2F.distGe2 (V x y:L2F L): ⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) ≤
    dist (APF.RMA.box x (comp _ (ofApply4 s ρ) V)) (APF.RMA.box y (comp _ (ofApply4 s ρ) V)) := by
  refine ge_of_tendsto' (((tendstoGtMaxMin2 s ρ V).tendstoGtTop90 x).dist ((tendstoGtMaxMin2 s ρ V).tendstoGtTop90 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (distBd249 _ (monotoneGtCard s ρ n) V x y)
/-- 用阶梯值控制V.step g -/
theorem APF.L2F.stepBd58 {φ:ℝ → ℝ} (hφ:PrimesPmin φ) (V:L2F L) (g:ℝ):V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_:b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl
/-- 用V.step g控制阶梯值 -/
theorem APF.L2F.stepBd44 {φ:ℝ → ℝ} (hφ:PrimesPmin φ) (V:L2F L) {g a:ℝ} (h: ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)
/-- 由单调性证阶梯值的上下界 -/
theorem APF.L2F.stepBd33 {φ:ℝ → ℝ} (hφ:PrimesPmin φ) (V:L2F L) (g a:ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (stepBd58 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => stepBd44 hφ V fun _ hb => (hφ.mono hb.le).trans_lt h
/-- 线性组合证阶梯值的上下界 -/
theorem APF.L2F.cLeStep {x Z:L2F L} {A α β:ℝ} (hx:LowS x A) {c:L} (hβ:c ≤ Z.step β)
    (hα: ∀ a > α, Z.step a ≤ c) (completionE:α+2*A ≤ β) (t:ℝ):c ≤ (APF.RMA.box x Z).step t ∨ (APF.RMA.box x Z).step t ≤ c := by
  refine (le_or_gt t (-A+β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((stepBd3 x Z (-A) β).trans ((APF.RMA.box x Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [stepEqIcc]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le
/-- 线性组合证阶梯值的上下界 -/
theorem APF.L2F.stepLeApply {x:L2F L} {A:ℝ≥0} (hx:LowS x A) (V:L2F L) {g:ℝ} (hg:g ∈ s) (t:ℝ) :
    V.step g ≤ (APF.RMA.box x (comp _ (ofApply4 s (2*A)) V)).step t ∨
      (APF.RMA.box x (comp _ (ofApply4 s (2*A)) V)).step t ≤ V.step g := by
  refine cLeStep hx (α := ofapplyA s (2*A) g-2*A) (stepBd58 _ V g)
    (fun a ha => stepBd44 _ V fun b hb => ?_) (by simp) t
  have := ofApplyBd s (2*A) hg hb
  push_cast at this
  linarith
end
end
end
end

/- P.M57948 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.BinFm.CeilLeCast
open RMA L2F
variable {L:Type*} [CRL L] {z z':L2F L}
/-- 将z.step化为阶梯值 -/
def Step6 (z:L2F L):Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)
/-- 改写证转换数域得LowS z R -/
theorem Step6.exComputableCase (h:Step6 z) {R:ℕ} (low:z.step (-R) = ⊤) (high:z.step (R+1) = ⊥) :
    LowS z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have:(R:ℤ)+1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)
/-- 由le_antisymm推得step61 -/
theorem Step6.step61 (h:Step6 z) (h':Step6 z') (c:ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c-a) = ⨆ a:ℤ, z.step a ⊓ z'.step (⌈c⌉ - a:ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a:ℝ) (inf_le_inf_left _ ?_))
  · have: ⌈c⌉ - ⌈a⌉ ≤ ⌈c-a⌉ := by
      have := Int.ceil_add_le (c-a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c-a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c-a), Int.ceil_sub_intCast]
/-- 把阶梯值化为上确界 -/
theorem Step6.stepEqIcc (h:Step6 z) (h':Step6 z') (c:ℝ) :
    (APF.RMA.box z z').step c = ⨆ a:ℤ, z.step a ⊓ z'.step (⌈c⌉ - a:ℤ) := by
  rw [L2F.stepEqIcc]
  simp only [h.step61 h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ)-1 < c by linarith [Int.ceil_lt_add_one c])
    have statement_eq_proof_type: ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [statement_eq_proof_type])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)
/-- 改写得Step6 (APF.RMA.box z z') -/
theorem Step6.box (h:Step6 z) (h':Step6 z'):Step6 (APF.RMA.box z z') := fun c => by
  rw [h.stepEqIcc h', h.stepEqIcc h', Int.ceil_intCast]
/-- 推出LowS (APF.RMA.box z z') (R+R') -/
theorem sumConst {R R':ℝ} (h:LowS z R) (h':LowS z' R'):LowS (APF.RMA.box z z') (R+R') where
  low c hc := by
    have := stepBd3 z z' (-R) (c+R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R+(c+R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [L2F.stepEqIcc]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]
/-- 把上取整化为⌈a/n⌉ -/
private theorem posPosEq (a:ℝ) {n:ℕ} (hn:0 < n): ⌈(⌈a⌉ : ℝ)/n⌉ = ⌈a/n⌉ := by
  have pos:(0:ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k*n)
/-- 化简证0:L2F L满足Step6 -/
theorem Step6.aevalIff:Step6 (0:L2F L) := fun a => by
  simp only [stepEqBot, Int.cast_nonpos, Int.ceil_nonpos]
/-- 改写证Step6对数乘的封闭性 -/
theorem Step6.smul (h:Step6 z) (n:ℕ):Step6 ((n:ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, RMA.valEqZero3]
    exact Step6.aevalIff
  · intro a
    have ne:(n:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [stepBd ne, stepBd ne, h, h (_/_), NNReal.coe_natCast, posPosEq a hn]
/-- 改写得Step6 (z.shift q) -/
theorem Step6.natAbsA (h:Step6 z) (q:ℤ):Step6 (z.shift q) := fun a => by
  rw [natAbsEqStep, natAbsEqStep, h, Int.ceil_sub_intCast, Int.cast_sub]
/-- 对n归纳，把积分化为和式 -/
private theorem intEqRange {g:ℝ → ℝ} (hg: ∀ a, g a = g (⌈a⌉ : ℤ))
    (int: ∀ a b, IntervalIntegrable g volume a b) (m:ℤ) (n:ℕ) :
    ∫ a in (m-n:ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le:(m-(n+1:ℕ):ℝ) ≤ m-n := by push_cast; linarith
    have cell:EqOn g (fun _ => g (m-n)) (Ioc (m-(n+1:ℕ):ℝ) (m-n)) := fun a ha => by
      have: ⌈a⌉ = m-n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m-n)) (int _ _),
      (add_comm), intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp
/-- 环化简，把配对展开为求和 -/
theorem Step6.matEqRange8 (h:Step6 z) {R:ℕ} (hR:LowS z R) (y:L2F L) :
    cPair z y = -R*y.mom1 + ∑ i ∈ Finset.range (2*R), cPair (ofLatEl (z.step (R-i))) y := by
  have := intEqRange (g := fun a => cPair (ofLatEl (z.step a)) y) (fun a => by rw [← h a])
    (intervalGtMat z y) R (2*R)
  rw [mat60 R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring
/-- 以交的值计算配对 -/
theorem Step6.matEqRange2 (h:Step6 z) {R:ℕ} (hR:LowS z R) (S:L) :
    cPair (ofLatEl S) z+R*val S = ∑ i ∈ Finset.range (2*R), val (S ⊓ z.step (R-i)) := by
  simp only [matE (ofLatEl S), h.matEqRange8 hR, matIdEq, mat29, inf_comm S]
  ring
/-- 将和展开为有限和 -/
theorem Step6.addEqRange (h:Step6 z) {R:ℕ} (hR:LowS z R) :
    z.mom1+R*totalRank L = ∑ i ∈ Finset.range (2*R), val (z.step (R-i)) := by
  simpa only [top3, top_inf_eq, totalRank] using h.matEqRange2 hR ⊤
/-- 归纳，把二重和化为有限和 -/
private theorem range130 (f:ℕ → ℝ) (n:ℕ): ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2*(n-i:ℝ)-1)*f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col: ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row: ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift: ∑ i ∈ Finset.range n, (2*((n+1:ℕ)-i:ℝ)-1)*f i =
        ∑ i ∈ Finset.range n, (2*(n-i:ℝ)-1)*f i+2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring
/-- 环化简，把幂化为和 -/
theorem Step6.powEqRk (h:Step6 z) {R:ℕ} (hR:LowS z R) :
    radius z^2 = R^2*totalRank L + ∑ i ∈ Finset.range (2*R), (2*(R-i:ℝ)-1)*val (z.step (R-i)) := by
  have meet: ∀ i k:ℕ, z.step (R-i) ⊓ z.step (R-k) = z.step (R-(min i k:ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have cardBd2: ∀ i:ℕ, cPair (ofLatEl (z.step (R-i))) z =
      ∑ k ∈ Finset.range (2*R), val (z.step (R-(min i k:ℕ)))-R*val (z.step (R-i)) := fun i => by
    simp only [← meet, ← h.matEqRange2 hR, add_sub_cancel_right]
  have split: ∑ i ∈ Finset.range (2*R), (2*((2*R:ℕ)-i:ℝ)-1)*val (z.step (R-i)) =
      ∑ i ∈ Finset.range (2*R), (2*(R-i:ℝ)-1)*val (z.step (R-i)) +
        2*R * ∑ i ∈ Finset.range (2*R), val (z.step (R-i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← matEqPow, h.matEqRange8 hR]
  simp only [cardBd2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [range130 fun i => val (z.step (R-i)), split, ← h.addEqRange hR]
  ring
end APF.BinFm.CeilLeCast
end
end

/- P.M36691 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L:Type*} [CRL L]
/-- 将integratedDeg展开为积分 -/
theorem deg2 {f:L → ℝ} {x:L2F L}
    (h:Integrable fun a => f (x.step a)-if a ≤ 0 then f ⊤ else 0) :
    integratedDeg f x = ∫ a, (f (x.step a)-if a ≤ 0 then f ⊤ else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) h, compl_Ioi, integratedDeg]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]
/-- 证明x.step a可积 -/
theorem intgGtStep10 {f:L → ℝ} (h0:f ⊥ = 0) {x:L2F L} (hx:(range x.step).Finite) :
    Integrable fun a => f (x.step a)-if a ≤ 0 then f ⊤ else 0 := by
  obtain ⟨c, hc⟩: ∃ c, f ⊤ = c*val (⊤ : L) := by
    rcases eq_or_ne (⊤ : L) ⊥ with h | h
    · exact ⟨0, by rw [h, h0, zero_mul]⟩
    · exact ⟨_, (div_mul_cancel₀ _ fun e => h (CRL.aEqBot e.le)).symm⟩
  have h₁ := intgGtStep3 hx (fun S => f S-c*val S) (by simp [h0, CRL.val_bot]) (by simp [hc])
  refine (h₁.add ((intgGtStep ⊤ x).const_mul c)).congr (.of_forall fun a => ?_)
  simp only [Pi.add_apply, top_inf_eq, hc]
  split_ifs <;> ring
end ValBotLiminfLe
end APF
end
end

/- P.M45105 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
section Chain
variable {α:Type*} [PartialOrder α] {s:ℝ → α} (anti:Antitone s) (fin:(range s).Finite)
include anti fin
/-- 证明s a可测 -/
theorem msGt15 {β:Type*} [MeasurableSpace β] (χ:α → β):Measurable fun a => χ (s a) :=
  fun t _ => by
    have:(fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet
/-- 证明s a可积 -/
theorem intgGtSub {T B:α} {lo hi:ℝ} (low: ∀ a ≤ lo, s a = T) (high: ∀ a ≥ hi, s a = B)
    (χ:α → ℝ) (h₀:χ B = 0):Integrable fun a => χ (s a)-if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have measGt:Measurable fun a => χ (s a)-if a ≤ 0 then χ T else 0 :=
    (msGt15 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded:IntegrableOn (fun a => χ (s a)-if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne measGt.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 将integratedDeg展开为积分 -/
theorem deg2 {deg:L → ℝ} {x:L2F L}
    (int:Integrable fun a => deg (x.step a)-if a ≤ 0 then deg ⊤ else 0) :
    integratedDeg deg x = ∫ a, (deg (x.step a)-if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDeg]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]
/-- 分类得∫ a,χ (x.step a)≤2*R*c -/
theorem LowS.tailLeReal {x:L2F L} {R:ℝ} (hR:LowS x R) (hRNonneg:0 ≤ R) (hx:(range x.step).Finite)
    (χ:L → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) {c:ℝ} (h: ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2*R*c := by
  have int:Integrable ((Ioc (-R) R).indicator fun _:ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (intgGtStep3 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha:a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
/-- 证明积分的收敛性 -/
theorem tendstoGtLam8 {ι:Type*} {l:Filter ι} {x:L2F L} (hx:(range x.step).Finite) (χ:ι → L → ℝ)
    (h₀: ∀ i, χ i ⊥ = 0) (h₁: ∀ i, χ i ⊤ = 0) (lim: ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exHxStep hx
  have bound:Tendsto (fun i => 2*(R:ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2*(R:ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.tailLeReal R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))
section shift8
variable {L':Type*} [CRL L'] {ι:Type*} {l:Filter ι} (f:ι → L →o L') (hvAux: ∀ i a, val (f i a) = val a)
  (ht: ∀ i, f i ⊤ = ⊤) (lim: ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim
/-- 由同余性证极限为零 -/
private theorem tendstoGtMat24 (S:L) {y:L2F L} (hy:(range y.step).Finite) :
    Tendsto (fun i => cPair (ofLatEl (f i S)) (mapRank (f i) (hvAux i) (ht i) y)-cPair (ofLatEl S) y) l (𝓝 0) := by
  refine (tendstoGtLam8 hy (fun i T => val (f i S ⊓ f i T)-val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [bot2 (f i) (hvAux i), CRL.val_bot]
  · simp [ht, hvAux]
  · rw [stepE3, stepE3, ← integral_sub (intgGtStep _ _)
      (intgGtStep _ _)]
    simp only [stepE2, hvAux, sub_sub_sub_cancel_right]
/-- 由同余性证极限为零 -/
private theorem tendstoGtMat26 {x y:L2F L} (hx:(range x.step).Finite) (hy:(range y.step).Finite) :
    Tendsto (fun i => cPair (mapRank (f i) (hvAux i) (ht i) x) (mapRank (f i) (hvAux i) (ht i) y)-cPair x y) l (𝓝 0) := by
  refine (tendstoGtLam8 hx (fun i S => cPair (ofLatEl (f i S)) (mapRank (f i) (hvAux i) (ht i) y)-cPair (ofLatEl S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendstoGtMat24 f hvAux ht lim S hy).congr fun i => ?_
  · simp [bot2 (f i) (hvAux i), botEqZero]
  · simp [ht, top3, msSndEq]
  · rw [integrableEqStep, integrableEqStep, ← integral_sub (intgGtStep2 _ _) (intgGtStep2 _ _)]
    simp only [stepE2, msSndEq, sub_sub_sub_cancel_right]
/-- 由amEqSupp推得tendstoGtMat8 -/
theorem tendstoGtMat8 (x y:L2F L) :
    Tendsto (fun i => cPair (mapRank (f i) (hvAux i) (ht i) x) (mapRank (f i) (hvAux i) (ht i) y)) l (𝓝 (cPair x y)) := by
  have amEqSupp: ∀ i z, radius (mapRank (f i) (hvAux i) (ht i) z) = radius z := fun i z => (mat18 _ _ _ z z).2
  have short: ∀ i z z', dist (mapRank (f i) (hvAux i) (ht i) z) (mapRank (f i) (hvAux i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (lipschitzWithA (f i) (hvAux i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, derivationRatFunc_2⟩ := rangeStrictBd x (ε := ε/5/(radius y+1)) (by have := valNN y; positivity)
  obtain ⟨y', -, hy', -, valueEqZero_14⟩ := rangeStrictBd y (ε := ε/5/(radius x'+1)) (by have := valNN x'; positivity)
  rw [lt_div_iff₀ (by have := valNN y; positivity)] at derivationRatFunc_2
  rw [lt_div_iff₀ (by have := valNN x'; positivity)] at valueEqZero_14
  filter_upwards [Metric.tendsto_nhds.1 (tendstoGtMat26 f hvAux ht lim hx' hy') (ε/5) (by positivity)]
    with i hi
  have h₁ := matLeDist2 y x x'
  have h₂ := matLeDist2 x' y y'
  have h₃ := (matLeDist2 (mapRank (f i) (hvAux i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (valNN _))
  have h₄ := (matLeDist2 (mapRank (f i) (hvAux i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (valNN _))
  rw [amEqSupp] at h₃ h₄
  rw [matE y, matE y] at h₁
  rw [matE (mapRank (f i) (hvAux i) (ht i) y), matE (mapRank (f i) (hvAux i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end shift8
end L2F
end APF
end
end

/- P.M68759 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
variable {L:Type*} [CRL L] {x:L2F L}
/-- 将integratedDeg值化为χ S -/
theorem stepIocEq {χ:L → ℝ} (h₀:χ ⊥ = 0) (S:L):integratedDeg χ (ofLatEl S) = χ S := by
  have pos: ∫ a in Ioi (0:ℝ), χ ((ofLatEl S).step a) = ∫ _ in Ioc (0:ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [stepEqBot3 S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [stepEqS S ha.1 ha.2]
  have neg: ∫ a in Iic (0:ℝ), (χ ((ofLatEl S).step a)-χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [stepEqTop S ha, sub_self]
  rw [integratedDeg, pos, neg]
  simp
/-- 化简核对integratedDeg的等式 -/
theorem ioiDeg {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
    (χ:L' → ℝ) (x:L2F L):integratedDeg χ (mapRank f hvAux ht x) = integratedDeg (fun S => χ (f S)) x := by
  simp only [integratedDeg, stepE2, ht]
/-- 验证rangeStep6 -/
theorem rangeStep6 {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
    (hx:(range x.step).Finite):(range (mapRank f hvAux ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))
variable (hx:(range x.step).Finite)
include hx
/-- 逐点证x.step可积 -/
theorem intOnGtStep3 (χ:L → ℝ) {s:Set ℝ} (hs:volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split:(fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a)]
    · rw [indicator_of_mem (by exact rfl)]
    · intro S _ hS
      apply indicator_of_notMem
      exact fun h => hS h.symm
    · simp
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet
/-- 改写证x.step可积 -/
theorem intOnGtStep4 {χ:L → ℝ} (h₀:χ ⊥ = 0):IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exHxStep hx
  refine (intOnGtStep3 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
/-- 改写证x.step可积 -/
theorem intOnGtStep2 (χ:L → ℝ):IntegrableOn (fun a => χ (x.step a)-χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exHxStep hx
  refine (intOnGtStep3 hx (fun S => χ S-χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]
/-- 证明integratedDeg保持减法 -/
theorem ioiDeg2 {χ ψ:L → ℝ} (h₀:χ ⊥ = 0) (h₀':ψ ⊥ = 0) :
    integratedDeg (fun S => χ S-ψ S) x = integratedDeg χ x-integratedDeg ψ x := by
  simp only [integratedDeg, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (intOnGtStep4 hx h₀) (intOnGtStep4 hx h₀'),
    integral_sub (intOnGtStep2 hx χ) (intOnGtStep2 hx ψ)]
  ring
/-- 将integratedDeg展开为有限和 -/
theorem ioiDeg3 {ι:Type*} (s:Finset ι) {χ:ι → L → ℝ} (h₀: ∀ i, χ i ⊥ = 0) :
    integratedDeg (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedDeg (χ i) x := by
  simp only [integratedDeg, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => intOnGtStep4 hx (h₀ i),
    integral_finsetSum _ fun i _ => intOnGtStep2 hx (χ i)]
/-- 将integratedDeg展开为积分 -/
theorem ioiDegEqStep {χ:L → ℝ} (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0):integratedDeg χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (intgGtStep3 hx χ h₀ h₁), compl_Ioi, integratedDeg]
  simp only [h₁, sub_zero]
/-- 比较integratedDeg在χ和ψ处 -/
theorem ioiBd2 {χ ψ:L → ℝ} (h₀:χ ⊥ = 0) (h₀':ψ ⊥ = 0) (h₁:χ ⊤ = ψ ⊤)
    (le: ∀ a, χ (x.step a) ≤ ψ (x.step a)):integratedDeg χ x ≤ integratedDeg ψ x := by
  rw [← sub_nonneg, ← ioiDeg2 hx h₀' h₀, ioiDegEqStep hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)
end L2F
end APF
end
end

/- P.M03533 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
section
namespace L2F
end L2F
open APF.L2F
open RMA RLat
variable {L:Type*} [CRL L] {χ ψ:L → ℝ} {x y:L2F L}
/-- 用差定义step9 -/
def L2F.step9 (χ:L → ℝ) (x:L2F L) (a:ℝ):ℝ := χ (x.step a)-if a ≤ 0 then χ ⊤ else 0
/-- 将integratedDeg展开为积分 -/
theorem L2F.step30 (int:Integrable (step9 χ x)):integratedDeg χ x = ∫ a, step9 χ x a :=
  deg2 int
/-- 改写证integratedDeg为零 -/
theorem L2F.ioiEqZero (h₀:χ ⊥ = 0):integratedDeg χ (0:L2F L) = 0 := by rw [← botEqZero, stepIocEq h₀, h₀]
/-- 将integratedDeg化为积 -/
theorem L2F.mul135 (c:ℝ) (χ:L → ℝ) (x:L2F L):integratedDeg (fun S => c*χ S) x = c*integratedDeg χ x := by
  simp only [integratedDeg, ← mul_sub, integral_const_mul, mul_add]
/-- 把积分化为积 -/
private theorem L2F.intId30 {s:Set ℝ} (hs:MeasurableSet s) {t:ℝ} (ht:0 < t)
    (midNumbers: ∀ a, a/t ∈ s ↔ a ∈ s) (f:ℝ → ℝ): ∫ a in s, f (a/t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, midNumbers])
/-- 分情形，将integratedDeg化为积 -/
theorem L2F.mul265 (h₀:χ ⊥ = 0) (t:ℝ≥0) (x:L2F L):integratedDeg χ (t • x) = t*integratedDeg χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, ioiEqZero h₀, NNReal.coe_zero, zero_mul]
  have pos:(0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integratedDeg, stepBd ht, mul_add]
  rw [intId30 measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    intId30 measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a)-χ ⊤]
/-- 分情形，把积分化为积 -/
theorem L2F.step48 {ε:L → ℝ≥0∞} (h₀:ε ⊥ = 0) (h₁:ε ⊤ = 0) (t:ℝ≥0) (x:L2F L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stepEqBot, apply_ite ε, h₀, h₁]
  have ht':(t:ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [stepBd ht, div_eq_mul_inv, this]
/-- 以乘C的积约束差 -/
theorem L2F.subLeDist25 {C:ℝ} (hC:0 ≤ C) (evalBd: ∀ S T, χ S-χ T ≤ C*rkDist S T)
    (hx:Integrable (step9 χ x)) (hy:Integrable (step9 χ y)) :
    integratedDeg χ x-integratedDeg χ y ≤ C * √(totalRank L)*dist x y := by
  rw [step30 hx, step30 hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integrableLeDist x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, step9, sub_sub_sub_cancel_right] using evalBd _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrableLeDist x y).2 hC
/-- 改写得χ S-χ T≤C*rkDist S T -/
theorem RLat.subLeMul3 {C:ℝ} (botBotGt: ∀ S T, T ≤ S → |χ S-χ T| ≤ C*(val S-val T))
    (S T:L):χ S-χ T ≤ C*rkDist S T := by
  have h₁ := (abs_le.1 (botBotGt S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (botBotGt T (S ⊓ T) inf_le_right)).1
  rw [add27]
  linarith
/-- 二元型滤过中step9 χ x可积 -/
theorem L2F.intgStep {lo hi:ℝ → ℝ} (measGt:Measurable fun a => χ (x.step a))
    (hlo:Integrable fun a => lo a-if a ≤ 0 then χ ⊤ else 0)
    (hhi:Integrable fun a => hi a-if a ≤ 0 then χ ⊤ else 0)
    (le: ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a):Integrable (step9 χ x) :=
  integrable_of_le_of_le (measGt.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi
/-- 分类证x.truncate属于Icc -/
theorem L2F.iccMem6 (A:ℝ≥0) (x:L2F L):x.truncate A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [stepE, step11, stepEqBot]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [stepE, step23, stepEqBot]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]
end
end APF
end
end

/- P.M49463 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 分类证Ioi可积 -/
theorem intOnGtIoi2 {J:Type*} [Countable J] {c r:J → ℝ} (hc: ∀ l, 0 ≤ c l)
    (hs:Summable fun l => r l^2*c l) {g:ℝ → ℝ} (anti:Antitone g) (pos: ∀ a, 0 ≤ g a)
    (le: ∀ a > 0, ENNReal.ofReal (g a) ≤ ∑' l, (Iic (r l)).indicator (fun _ => ENNReal.ofReal (c l)) a) :
    IntegrableOn (fun a => a*g a) (Ioi 0) := by
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => mul_nonneg ha.le (pos a))]
  calc ∫⁻ a in Ioi 0, ENNReal.ofReal (a*g a)
      ≤ ∫⁻ a in Ioi 0, ∑' l, (Iic (r l)).indicator (fun _ => ENNReal.ofReal (r l*c l)) a := by
        refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
        rw [ENNReal.ofReal_mul ha.le]
        refine (mul_le_mul_right (le a ha) _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun l => ?_
        by_cases h:a ∈ Iic (r l)
        · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul ha.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (hc l))
        · simp [indicator_of_notMem h]
    _ = ∑' l, ENNReal.ofReal (r l*c l)*volume (Iic (r l) ∩ Ioi 0) := by
        rw [lintegral_tsum fun l => (measurable_const.indicator measurableSet_Iic).aemeasurable]
        simp only [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    _ ≤ ∑' l, ENNReal.ofReal (r l^2*c l) := by
        refine tsum_le_tsum fun l => ?_
        rw [Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
        rcases le_total 0 (r l) with h | h
        · rw [← ENNReal.ofReal_mul (mul_nonneg h (hc l))]
          exact le_of_eq (by congr 1; ring)
        · simp [ENNReal.ofReal_of_nonpos h]
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (sq_nonneg _) (hc l)) hs]
        exact ENNReal.ofReal_lt_top
/-- 用和式控制上确界 -/
theorem CRL.sumBd49 {L:Type*} [CRL L] {J:Type*} {a:J → L} (h:Summable fun j => val (a j)) :
    val (⨆ j, a j) ≤ ∑' j, val (a j) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CRL.supStrictBd a hε
  have fin: ∀ s:Finset J, val (s.sup a) ≤ ∑ j ∈ s, val (a j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [CRL.val_bot]
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sum_insert hj]
      linarith [RLat.val_sup_add_val_inf (a j) (s.sup a), CRL.padicNonneg (a j ⊓ s.sup a)]
  linarith [fin s, h.sum_le_tsum s fun j _ => CRL.padicNonneg (a j)]
namespace L2F
variable {L:Type*} [CRL L]
/-- 用交与并展开S -/
theorem IsOpp.sEqStep3 {x x':L2F L} (h:IsOpp x x') {S:L} (hS:PairingsAt x x' S) (a:ℝ) :
    S = S ⊓ x.step a ⊔ S ⊓ ⨆ b ∈ Ioi (-a), x'.step b := by
  set C := ⨆ b ∈ Ioi (-a), x'.step b
  have atoms:{b | 0 < x.rankMes {t | id t = b}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have algMap17: ∃ᶠ b in 𝓝[<] a, x.rankMes {b} = 0 := (nhdsLT_basis a).frequently_iff.2 fun l hl => by
    obtain ⟨b, hb, hb'⟩ := (atoms.dense_compl ℝ).exists_between hl
    exact ⟨b, hb', by simpa using hb⟩
  have bound: ∃ᶠ b in 𝓝[<] a, val S-val (S ⊓ x.step a)-val (S ⊓ C)+val (x.step a) ≤ val (x.step b) := by
    refine (algMap17.and_eventually self_mem_nhdsWithin).mono fun b ⟨hb, hba⟩ => ?_
    have h₁ := RLat.val_sup_add_val_inf (S ⊓ x.step b) (S ⊓ x'.step (-b))
    rw [← (h.sEqStep2 S).1 hS b hb] at h₁
    have h₂:val (S ⊓ x'.step (-b)) ≤ val (S ⊓ C) :=
      strictMonotoneLe (inf_le_inf_left S (le_iSup₂_of_le (-b) (neg_lt_neg hba) le_rfl))
    linarith [RLat.subLeAdd S (x.anti hba.le), padicNonneg (S ⊓ x.step b ⊓ (S ⊓ x'.step (-b)))]
  have lim := isClosed_Ici.mem_of_frequently_of_tendsto bound (tendstoGtStep x a)
  have disjointSpan:S ⊓ x.step a ⊓ (S ⊓ C) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans (h.isComplIoi a).inf_eq_bot.le)
  have h₃ := RLat.val_sup_add_val_inf (S ⊓ x.step a) (S ⊓ C)
  rw [disjointSpan, CRL.val_bot] at h₃
  exact (RLat.aEqB3 (sup_le inf_le_left inf_le_left) (by linarith [mem_Ici.1 lim])).symm
/-- 用外延性证函数可求和 -/
theorem summGtStep (x:L2F L) {δ:ℝ} (hδ:0 < δ) :
    Summable fun i:ℤ => (i:ℝ)^2*(val (x.step (i*δ))-val (x.step ((i+1:ℤ)*δ))) := by
  have measGt:Measurable fun a:ℝ => (⌊a/δ⌋ : ℝ) := by fun_prop
  have mem:MemLp (fun a:ℝ => (⌊a/δ⌋ : ℝ)) 2 x.rankMes := by
    have := (((memLpA x).mul_const δ⁻¹).norm.add (memLp_const (μ := x.rankMes) (1:ℝ)))
    refine this.mono' measGt.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, ← div_eq_mul_inv]
    rw [abs_le]
    constructor <;>
      linarith [Int.floor_le (a/δ), Int.lt_floor_add_one (a/δ), le_abs_self (a/δ), neg_abs_le (a/δ)]
  have cell: ∀ i:ℤ, (fun a:ℝ => ⌊a/δ⌋) ⁻¹' {i} = Ici (i*δ) \ Ici ((i+1:ℤ)*δ) := fun i => by
    ext a
    simp [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have sum := hasSum_integral_iUnion (μ := x.rankMes) (f := fun a => (⌊a/δ⌋ : ℝ)^2)
    (s := fun i:ℤ => (fun a:ℝ => ⌊a/δ⌋) ⁻¹' {i}) (fun i => cell i ▸ measurableSet_Ici.diff measurableSet_Ici)
    (fun i j hij => (Set.disjoint_singleton.2 hij).preimage _) mem.integrable_sq.integrableOn
  refine sum.summable.congr fun i => ?_
  rw [setIntegral_congr_fun (g := fun _ => (i:ℝ)^2) (cell i ▸ measurableSet_Ici.diff measurableSet_Ici)
    (fun a ha => by simp only [show ⌊a/δ⌋ = i from ha]), setIntegral_const, cell, smul_eq_mul, mul_comm,
    measureReal_sdiff (Ici_subset_Ici.2 (by push_cast; linarith)) measurableSet_Ici, rankstep, rankstep]
end L2F
end APF
end
end

/- P.M58294 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L] {x x' n n' y:L2F L} {S T:L}
/-- 线性组合传递stepCan条件 -/
theorem IsOpp.matNonposMat2 (hx:IsOpp x x') (hn:IsOpp n n') (h:stepCan n n' x) (h':stepCan n n' x') :
    stepCan x x' n ∧ stepCan x x' n' := by
  rw [hn.sEqStep, matE x, matE x] at h
  rw [hn.sEqStep, matE x', matE x'] at h'
  rw [hx.sEqStep, hx.sEqStep]
  constructor <;> linarith [hx.matNonpos n, hx.matNonpos n']
/-- 线性组合传递PairingsAt条件 -/
theorem IsOpp.unfoldNonpos (h:IsOpp x x') (hS:PairingsAt x x' S) (hT:PairingsAt x x' T) :
    PairingsAt x x' (S ⊔ T) ∧ PairingsAt x x' (S ⊓ T) := by
  unfold PairingsAt at *
  constructor <;> linarith [h.matNonpos (ofLatEl (S ⊔ T)), h.matNonpos (ofLatEl (S ⊓ T)), matBd20 x S T,
    matBd20 x' S T]
/-- 化简得PairingsAt x x'⊥ -/
theorem mapA2 (x x':L2F L):PairingsAt x x' ⊥ := by simp [PairingsAt, botEqZero]
/-- 改写得x.mom1+x'.mom1=0 -/
theorem IsOpp.addEqZero3 (h:IsOpp x x'):x.mom1+x'.mom1 = 0 := by rw [← addE, h, valEqZero6]
/-- 化简得PairingsAt x x'⊤ -/
theorem IsOpp.mapAuxL (h:IsOpp x x'):PairingsAt x x' ⊤ := by
  simpa [PairingsAt, topEqConst, matEqMul] using h.addEqZero3
/-- 归纳证取并保持PairingsAt -/
theorem IsOpp.supA (h:IsOpp x x') {J:Type*} (s:Finset J) {A:J → L}
    (hA: ∀ j ∈ s, PairingsAt x x' (A j)):PairingsAt x x' (s.sup A) :=
  Finset.sup_induction (mapA2 x x') (fun _ a _ b => (h.unfoldNonpos a b).1) hA
/-- 推出PairingsAt (c•x) (c•x') S -/
theorem PairingsAt.smul (h:PairingsAt x x' S) (c:ℝ≥0):PairingsAt (c • x) (c • x') S := by
  rw [PairingsAt, matE2, matE2, ← mul_add, h, mul_zero]
/-- 点与超平面中有y=x' -/
theorem IsOpp.yE14 (h:IsOpp x x') (h':IsOpp x y) (hy:stepCan x x' y):y = x' :=
  h.equivEqZero hy h.constConst (Eq.trans h'.symm (Eq.symm h.symm))
/-- 改写得x.step a⊓x'.step b=⊥ -/
theorem IsOpp.step11 (h:IsOpp x x') {a b:ℝ} (hab:0 < a+b):x.step a ⊓ x'.step b = ⊥ := by
  have := stepBd3 x x' a b
  rwa [h, const2, constEqBot3 hab, le_bot_iff] at this
/-- 分情形得IsOpp x x' -/
theorem leGtConst (h: ∀ a b, 0 < a+b → x.step a ⊓ x'.step b = ⊥) (hm:0 ≤ x.mom1+x'.mom1):IsOpp x x' := by
  refine zId6 (fun a b => ?_) (by rwa [valEqZero6])
  rcases le_or_gt (a+b) 0 with hab | hab
  · rw [const2, constEqTop2 hab]; exact le_top
  · rw [h a b hab]; exact bot_le
/-- 线性组合传递IsOpp条件 -/
theorem IsOpp.natAbsA (h:IsOpp x x') (c:ℝ):IsOpp (x.shift c) (x'.shift (-c)) :=
  leGtConst (fun a b hab => h.step11 (by linarith))
    (by rw [natAbsEqAdd, natAbsEqAdd]; linarith [h.addEqZero3])
/-- 线性组合得dist x' n'=dist x n -/
theorem IsOpp.dist11 (hx:IsOpp x x') (hn:IsOpp n n') (h:stepCan n n' x') (h':stepCan x x' n) :
    dist x' n' = dist x n := by
  rw [hn.sEqStep] at h
  rw [hx.sEqStep, matE n, matE n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, (mat21 hx).1, (mat21 hn).1]
  linarith
/-- 逐点，把truncate化为数乘 -/
theorem mul66 {c:ℝ≥0} (hc:c ≠ 0) (A:ℝ≥0) (x:L2F L):(c • x).truncate (c*A) = c • x.truncate A := by
  have hc':(0:ℝ) < c := by positivity
  apply APF.L2F.ext; funext a
  rw [stepE, stepBd hc, stepBd hc, stepE]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]
/-- 用外延性得dist x y≤2*R*√η -/
theorem distLeMul82 {R η:ℝ} (hR:0 ≤ R) (hx:LowS x R) (hy:LowS y R)
    (h: ∀ a, rkDist (x.step a) (y.step a) ≤ η):dist x y ≤ 2*R * √η := by
  have hη:0 ≤ η := (valNonneg8 _ _).trans (h 0)
  have int:Integrable (fun p:ℝ × ℝ => p.1-p.2) (rankMeas x y) := (integrableGt_2 x y).sub (intgGtMes2 x y)
  have isIntIff:Integrable (fun p:ℝ × ℝ => p.2-p.1) (rankMeas x y) := (intgGtMes2 x y).sub (integrableGt_2 x y)
  have swap: ∫ p, max (p.2-p.1) 0 ∂rankMeas x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← maxEqRel, mesId8 x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs: ∫ p, |p.1-p.2| ∂rankMeas x y = ∫ a, rkDist (x.step a) (y.step a) := by
    simp only [rel2]
    rw [integral_add (intgGtRel2 x y) (intgGtRel2 y x), ← swap, ← maxEqRel,
      ← integral_add int.pos_part isIntIff.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound: ∫ a, rkDist (x.step a) (y.step a) ≤ 2*R*η := by
    have e: ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2*R*η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => valNonneg8 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha:a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), valEqZero30]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), valEqZero30]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((distLeMes hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2*R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)
/-- 由截断误差控制距离 -/
theorem distBd77 {η:ℝ} (h: ∀ a, rkDist (x.step a) (y.step a) ≤ η) (A:ℝ≥0) :
    dist x y ≤ dist x (x.truncate A)+dist y (y.truncate A)+2*A * √η := by
  have opTgt:dist (x.truncate A) (y.truncate A) ≤ 2*A * √η :=
    distLeMul82 A.2 (lowEqLeft x A) (lowEqLeft y A) fun a => by
      rw [stepE, stepE]
      split_ifs
      exacts [(valEqZero30 _).trans_le ((valNonneg8 _ _).trans (h a)), h a,
        (valEqZero30 _).trans_le ((valNonneg8 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.truncate A) (y.truncate A) y, dist_comm y (y.truncate A)]
/-- 将dist化为距离 -/
theorem dist58 {L':Type*} [CRL L'] {y:L2F L'} (h:x.rankMes = y.rankMes) (A:ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqMax, distEqMax, h]
section Map
variable {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
/-- 改写核对cPair的等式 -/
theorem mat630 {V:L2F L} (h:cPair (mapRank f hvAux ht V) (mapRank f hvAux ht y) ≤ cPair V y) (a:ℝ) :
    cPair (ofLatEl (f (V.step a))) (mapRank f hvAux ht y) = cPair (ofLatEl (V.step a)) y := by
  rw [← stepE2 f hvAux ht, matEqMes2, matEqMes2, distEq f hvAux ht h]
/-- 将cPair值化为cPair x y -/
theorem mat311 {V:L2F L} (h:cPair (mapRank f hvAux ht V) (mapRank f hvAux ht y) ≤ cPair V y)
    (hx: ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) = cPair x y := by
  rw [integrableEqStep, integrableEqStep x y, msSndEq]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [stepE2, e]
  · rw [ht, topEqConst, topEqConst, matEqMul, matEqMul, msSndEq]
  · rw [bot2 f hvAux, botEqZero, botEqZero, matEqZero2, matEqZero2]
  · exact mat630 f hvAux ht h b
end Map
end L2F
end APF
end
end

/- P.M26886 -/
section
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 用和控制val -/
theorem stepBd52 (x y:L2F L) (a:ℝ) {r:ℝ} (hr:0 < r) :
    val (x.step a) ≤ val (y.step (a-r))+dist x y^2/r^2 := by
  have h:rel (x.step a) (y.step (a-r)) ≤ dist x y^2/r^2 :=
    (le_div_iff₀' (by positivity)).2 (relLeDist x y a hr)
  have := strictMonotoneLe (inf_le_right:x.step a ⊓ y.step (a-r) ≤ _)
  rw [rel] at h
  linarith
/-- 比较val第1参数的影响 -/
theorem stepBd40 {L':Type*} [CRL L'] {α:Type*} {l:Filter α} [l.NeBot] {x:α → L2F L}
    {y:α → L2F L'} {x₀:L2F L} {y₀:L2F L'} (hx:Tendsto x l (𝓝 x₀)) (hy:Tendsto y l (𝓝 y₀))
    (h: ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a:ℝ):val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendstoGtStep y₀ a) (eventually_nhdsWithin_of_forall fun b (hb:b < a) => ?_)
  have hr:0 < (a-b)/2 := by linarith
  set r := (a-b)/2 with hrd
  have lim:Tendsto (fun n => val (y₀.step b)+dist (y n) y₀^2/r^2+dist x₀ (x n)^2/r^2) l
      (𝓝 (val (y₀.step b)+dist y₀ y₀^2/r^2+dist x₀ x₀^2/r^2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := stepBd52 x₀ (x n) a hr
  have h₂ := stepBd52 (y n) y₀ (a-r) hr
  rw [show a-r-r = b by rw [hrd]; ring] at h₂
  linarith [h n (a-r)]
/-- 改写得x₀.rankMes=y₀.rankMes -/
theorem leStepBdEq {L':Type*} [CRL L'] {α:Type*} {l:Filter α} [l.NeBot] {x:α → L2F L}
    {y:α → L2F L'} {x₀:L2F L} {y₀:L2F L'} (hx:Tendsto x l (𝓝 x₀)) (hy:Tendsto y l (𝓝 y₀))
    (h: ∀ n a, val ((x n).step a) = val ((y n).step a)):x₀.rankMes = y₀.rankMes :=
  mesIciEq _ fun a => by
    rw [rankstep]
    exact le_antisymm (stepBd40 hy hx (fun n b => (h n b).ge) a)
      (stepBd40 hx hy (fun n b => (h n b).le) a)
/-- 分类得t•x≤t•y -/
theorem exactsLeRflLe (t:ℝ≥0) {x y:L2F L} (h:x ≤ y):t • x ≤ t • y := fun a => by
  rw [arLeftMat, arLeftMat, zEqCone, zEqCone]
  split_ifs
  exacts [le_rfl, h _]
/-- 分类得x.truncate A≤y.truncate A -/
theorem exactsLeRflLe3 (A:ℝ≥0) {x y:L2F L} (h:x ≤ y):x.truncate A ≤ y.truncate A := fun a => by
  rw [stepE, stepE]
  split_ifs
  exacts [le_rfl, h _, le_rfl]
/-- 逐点，把数乘化为平移 -/
theorem natAbs15 {t:ℝ≥0} (ht:t ≠ 0) (x:L2F L) (c:ℝ) :
    t • x.shift c = (t • x).shift (t*c) := by
  refine L2F.ext (funext fun a => ?_)
  rw [stepBd ht, natAbsEqStep, natAbsEqStep, stepBd ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
/-- 线性组合证明tendstoGtAbs -/
theorem tendstoGtAbs {α:Type*} {l:Filter α} {x:α → L2F L} {c:α → ℝ} {x₀:L2F L} {c₀:ℝ}
    (hx:Tendsto x l (𝓝 x₀)) (hc:Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).shift (c n)) l (𝓝 (x₀.shift c₀)) := by
  have bound: ∀ n, dist ((x n).shift (c n)) (x₀.shift c₀) ≤ dist (x n) x₀ + |c n-c₀| * √(totalRank L) :=
    fun n => (dist_triangle _ (x₀.shift (c n)) _).trans (add_le_add (dist17 _ _ _).le
      (distLeMul4 (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n-c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n-c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(totalRank L))
end L2F
end APF
end
end

/- P.M00188 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 线性组合得LowS x R' -/
theorem LowS.mono {x:L2F L} {R R':ℝ} (h:LowS x R) (le:R ≤ R'):LowS x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩
/-- 线性组合得LowS (ξ•x) (ξ*R) -/
theorem LowS.smul {x:L2F L} {R:ℝ} (h:LowS x R) (ξ:ℝ≥0):LowS (ξ • x) (ξ*R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.valEqZero3, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => constEqTop2 (by simpa using ha), fun a ha => constEqBot3 ha⟩
  · have hpos:(0:ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [stepBd hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)
/-- 逐点得x.truncate R=x -/
theorem LowS.lamE2 {x:L2F L} {R:ℝ≥0} (h:LowS x R):x.truncate R = x := by
  apply APF.L2F.ext; funext a
  rw [stepE]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]
/-- 阶梯滤过中有radius x≤R -/
theorem LowS.filterLeB {x:L2F L} {R:ℝ} (h:LowS x R) (hR:0 ≤ R) (hm:totalRank L ≤ 1):radius x ≤ R :=
  (sq_le_sq₀ (valNN x) hR).1 <| (powBd60 (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm
/-- 环化简得dist (x.shift c) x=|c| -/
theorem dist14 (hm:totalRank L = 1) (x:L2F L) (c:ℝ):dist (x.shift c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, intIoi, ← matEqPow, ← matEqPow, mat33,
    matE26, mat33, natAbsEqAdd, hm]
  congr 1
  ring
/-- 化简得|x.mom1-y.mom1|≤dist x y -/
theorem subLeDist2 (hm:totalRank L = 1) (x y:L2F L): |x.mom1-y.mom1| ≤ dist x y := by
  have h := matLeDist2 (const 1) x y
  have e:radius (const 1:L2F L) = 1 := by
    rw [← Real.sqrt_sq (valNN _), ← matEqPow, matEqMul, cardEqC, hm]
    simp
  rwa [matEqMul, matEqMul, e, one_mul, one_mul, one_mul] at h
end L2F
end APF
end
end

/- P.M81629 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA RLat
variable {L L':Type*} [CRL L] [CRL L']
/-- 改写得rel (f a) (f b)≤rel a b -/
theorem relBd72 {f:L → L'} (hf:Monotone f)
    (evalBd: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ val a-val b) (a b:L):rel (f a) (f b) ≤ rel a b := by
  have h₁ := evalBd a (a ⊓ b) inf_le_left
  have h₂ := strictMonotoneLe (hf.map_inf_le a b)
  rw [rel, rel]
  linarith
/-- 推出f (x₀.step a)≤y₀.step a -/
theorem stepBd29 {f:L → L'} (hf:Monotone f)
    (evalBd: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ val a-val b) {α:Type*} {l:Filter α} [l.NeBot]
    {x:α → L2F L} {y:α → L2F L'} {x₀:L2F L} {y₀:L2F L'} (hx:Tendsto x l (𝓝 x₀)) (hy:Tendsto y l (𝓝 y₀))
    (h: ∀ n a, f ((x n).step a) ≤ (y n).step a) (a:ℝ):f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => aLeB ?_
  obtain ⟨r, hr, rfl⟩: ∃ r > 0, b = a-r-r := ⟨(a-b)/2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound: ∀ n, r^2*rel (f (x₀.step a)) (y₀.step (a-r-r)) ≤ dist x₀ (x n)^2+dist (y n) y₀^2 := by
    intro n
    have h₁ := relBd2 (f (x₀.step a)) (f ((x n).step (a-r))) (y₀.step (a-r-r))
    have h₂ := relBd72 hf evalBd (x₀.step a) ((x n).step (a-r))
    have h₃ := relBd3 (h n (a-r)) (y₀.step (a-r-r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [relLeDist x₀ (x n) a hr, relLeDist (y n) y₀ (a-r) hr]
  have lim:Tendsto (fun n => dist x₀ (x n)^2+dist (y n) y₀^2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)
/-- 以乘2的积约束dist x y^2 -/
theorem distLeMul38 {x y:L2F L} {R:ℝ} (hx:LowS x R) (hy:LowS y R)
    (h: ∀ a, x.step a ≤ y.step a):dist x y^2 ≤ 2*R*(y.mom1-x.mom1) := by
  have e: ∫ p, |p.1-p.2| ∂rankMeas x y = y.mom1-x.mom1 := by
    rw [mes7 x y, mes6 x y, ← integral_sub (intgGtMes2 x y) (integrableGt_2 x y)]
    refine integral_congr_ae ((nullIciLe h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (distLeMes hx hy).1
/-- 用2*dist x y控制距离 -/
theorem distBd53 {x y:L2F L} {R:ℝ≥0} (hy:LowS y R):dist x (x.truncate R) ≤ 2*dist x y := by
  have h₁ := (lipschitzGtLam (L := L) R).dist_le_mul y x
  rw [hy.lamE2, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.truncate R)]
/-- 由截断误差控制距离 -/
theorem distBd80 (x:L2F L) {A B:ℝ≥0} (h:A ≤ B):dist x (x.truncate B) ≤ 2*dist x (x.truncate A) :=
  distBd53 ((lowEqLeft x A).mono h)
/-- 分类证LowS的等价判据 -/
theorem constIff {x:L2F L} {R:ℝ}:LowS x R ↔
    (∀ a, (const (-R):L2F L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R:L2F L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [constEqBot] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((constEqTop2 ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (constEqBot3 ha).le)⟩
/-- 推出radius x≤R*√(totalRank L) -/
theorem LowS.mulBd97 {x:L2F L} {R:ℝ} (h:LowS x R) (hR:0 ≤ R):radius x ≤ R * √(totalRank L) := by
  refine (pow_le_pow_iff_left₀ (valNN x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CRL.ordNonneg]
  exact powBd60 (h.low _ le_rfl) h.high
/-- 反证时用和式控制cPair -/
theorem matBd80 {J:Type*} (s:Finset J) {V y:L2F L} {z:J → L2F L}
    (pos: ∀ a, ∑ j ∈ s, cPair (ofLatEl (V.step a)) (z j) ≤ cPair (ofLatEl (V.step a)) y) (hm:y.mom1 = ∑ j ∈ s, (z j).mom1)
    (h:cPair V y ≤ ∑ j ∈ s, cPair V (z j)) (a:ℝ):cPair (ofLatEl (V.step a)) y ≤ ∑ j ∈ s, cPair (ofLatEl (V.step a)) (z j) := by
  obtain ⟨matLst, cplx14⟩: ∃ matLst:L2F L → ℝ → ℝ,
      ∀ w b, matLst w b = cPair (ofLatEl (V.step b)) w-if b ≤ 0 then w.mom1 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩: ∃ ε:ℝ → ℝ, ∀ b, ε b = cPair (ofLatEl (V.step b)) y - ∑ j ∈ s, cPair (ofLatEl (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int: ∀ w, Integrable (matLst w) := fun w => funext (cplx14 w) ▸ intgGtStep2 V w
  have eq: ∀ w, ∫ b, matLst w b = cPair V w := fun w => by simp only [cplx14, ← integrableEqStep]
  have split:ε = fun b => matLst y b - ∑ j ∈ s, matLst (z j) b := funext fun b => by
    simp only [hε, cplx14, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have revA:Integrable fun b => ∑ j ∈ s, matLst (z j) b := integrable_finsetSum s fun j _ => int _
  have hIntegrableEqInt:Integrable ε := split ▸ (int y).sub revA
  have nonneg:0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero: ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) revA, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg hIntegrableEqInt).1 zero
  have cont: ∀ w:L2F L, Tendsto (fun b => cPair (ofLatEl (V.step b)) w) (𝓝[<] a) (𝓝 (cPair (ofLatEl (V.step a)) w)) :=
    fun w => ((contGtMat.comp (Continuous.prodMk_left w)).tendsto _).comp (tendstoGtStep3 V a)
  have hTendstoEqBy_14:Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have:ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq hTendstoEqBy_14 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! hNeA
    have := measure_mono_null (s := Ioo l a) (fun b hb => hNeA b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le
end L2F
end APF
end
end

/- P.M37829 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F
section One
variable {L:Type*} [CRL L]
/-- 证明‖a‖^2可积 -/
theorem intgGtNorm2 (x:L2F L):Integrable (fun a:ℝ => ‖a‖ ^ 2) x.rankMes := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLpA x).integrable_sq
/-- 以积分表示距离平方 -/
theorem distEqEval (A:ℝ≥0) (x:L2F L):dist x (x.truncate A)^2 = ∫ a, evalA2 A a ∂x.rankMes := distEqMax A x
/-- 由单调性，把rankMes化为映射 -/
theorem monoMsEq {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L):(comp φ h x).rankMes = x.rankMes.map φ := by
  have hm := h.mono.measurable
  rw [rankMes, mes10, ← mapMes x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl
/-- 由截断误差控制距离 -/
theorem distBd233 {φ:ℝ → ℝ} (h:PrimesPmin φ) {K:ℝ≥0} (hK: ∀ a, |φ a| ≤ K*(1 + |a|)) (A:ℝ≥0)
    (x:L2F L):dist (comp φ h x) ((comp φ h x).truncate (K*(1+A))) ≤ K*dist x (x.truncate A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, distEqEval, distEqEval, monoMsEq,
    integral_map h.mono.measurable.aemeasurable (contEval _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((intgEval (intgGtNorm2 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [evalA2, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]
/-- 点与超平面中有LowS x R -/
theorem constIff2 {x:L2F L} {R:ℝ} (h₁:const (-R) ≤ x) (h₂:x ≤ const R):LowS x R :=
  constIff.2 ⟨h₁, h₂⟩
/-- 推出LowS (APF.RMA.box x y) (R+R') -/
theorem sumConst {x y:L2F L} {R R':ℝ} (hx:LowS x R) (hy:LowS y R'):LowS (APF.RMA.box x y) (R+R') := by
  have sum: ∀ c d:ℝ, (APF.RMA.box (const c:L2F L) (const d)) = const (c+d) := fun c d => by
    rw [constEqAbs, ← natAbsEqConst, natAbsE, natAbsEqConst]
  refine constIff2 ?_ ?_
  · rw [neg_add, ← sum]; exact boxInc (constIff.1 hx).1 (constIff.1 hy).1
  · rw [← sum]; exact boxInc (constIff.1 hx).2 (constIff.1 hy).2
end One
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {x y: ∀ i, L2F (L i)}
/-- 要求存在A控制距离 -/
def FilterDist (𝒰:Ultrafilter I) (x: ∀ i, L2F (L i)):Prop :=
  ∀ ε > 0, ∃ A:ℝ≥0, ∀ᶠ i in (𝒰:Filter I), dist (x i) ((x i).truncate A) ≤ ε
namespace FilterDist
/-- 由单调性得FilterDist 𝒰 x -/
theorem lowLeRfl {R:ℝ} (h: ∀ᶠ i in (𝒰:Filter I), LowS (x i) R):FilterDist 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).lamE2, dist_self]; exact hε.le⟩
/-- 由单调性得FilterDist 𝒰 x -/
theorem rootFilter (h: ∀ ε > 0, ∃ y, FilterDist 𝒰 y ∧ ∀ᶠ i in (𝒰:Filter I), dist (x i) (y i) ≤ ε):FilterDist 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, opTgt⟩ := h (ε/4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε/4) (by positivity)
  refine ⟨A, (opTgt.and hA).mono fun i hi => ?_⟩
  linarith [distBd53 (x := x i) (lowEqLeft (y i) A), dist_triangle (x i) (y i) ((y i).truncate A),
    hi.1, hi.2]
/-- 由单调性得FilterDist 𝒰 y -/
theorem congr (hx:FilterDist 𝒰 x) (h: ∀ᶠ i in (𝒰:Filter I), x i = y i):FilterDist 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1
/-- 由单调性得FilterDist 𝒰 x' -/
theorem valToNNRealCoe {L':I → Type u} [∀ i, CRL (L' i)] {x': ∀ i, L2F (L' i)} (hx:FilterDist 𝒰 x)
    (h: ∀ᶠ i in (𝒰:Filter I), (x' i).rankMes = (x i).rankMes):FilterDist 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [distEqMax, distEqMax, hi.2])) hi.1
/-- 由单调性得FilterDist 𝒰 x -/
theorem boxLim {μ:Measure ℝ} (h: ∀ᶠ i in (𝒰:Filter I), (x i).rankMes = μ):FilterDist 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendstoGeTop (x j)) ε hε).exists
  have hAj:dist (x j) ((x j).truncate A) ≤ ε := by
    rw [dist_comm]
    exact hA.le
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) hAj⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [distEqMax, distEqMax, hi, hj])
/-- 选取A控制距离 -/
theorem polyNeNum {ι:Type*} (s:Finset ι) {z:ι → ∀ i, L2F (L i)} (h: ∀ k ∈ s, FilterDist 𝒰 (z k)) {ε:ℝ}
    (hε:0 < ε): ∃ A:ℝ≥0, ∀ᶠ i in (𝒰:Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε/2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [distBd80 (z k i) (Finset.le_sup (f := A) hk)]
/-- 选取A控制距离 -/
theorem evalEqZero (hx:FilterDist 𝒰 x) (hy:FilterDist 𝒰 y) {ε:ℝ} (hε:0 < ε): ∃ A:ℝ≥0, ∀ᶠ i in (𝒰:Filter I),
    dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := polyNeNum Finset.univ (z := fun b:Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩
/-- 由单调性传递FilterDist条件 -/
theorem comp (hx:FilterDist 𝒰 x) {φ:ℝ → ℝ} (h:PrimesPmin φ):FilterDist 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.rankLePow
  have hK: ∀ a, |φ a| ≤ C.toNNReal*(1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε/(C.toNNReal+1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (distBd233 h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate A)]
/-- 由单调性传递FilterDist条件 -/
theorem box (hx:FilterDist 𝒰 x) (hy:FilterDist 𝒰 y):FilterDist 𝒰 fun i => (APF.RMA.box (x i) (y i)) := by
  refine rootFilter fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.evalEqZero hy (half_pos hε)
  refine ⟨fun i => (APF.RMA.box ((x i).truncate A) ((y i).truncate A)), lowLeRfl (.of_forall fun i =>
    sumConst (lowEqLeft _ A) (lowEqLeft _ A)), hA.mono fun i hi => (distBd _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]
end FilterDist
end APF.AemeasurableFst
end
end

/- P.M64749 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L:Type*} [CRL L]
/-- 要求BotTopLiminf含bot及top -/
structure BotTopLiminf (ε:L → ℝ≥0∞):Prop where
  bot:ε ⊥ = 0
  top:ε ⊤ = 0
  rankBd2: @LowerSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ ε
/-- 用积分定义suppLeUniv -/
def suppLeUniv (ε:L → ℝ≥0∞) (x:L2F L):ℝ≥0∞ := ∫⁻ a, ε (x.step a)
variable {ε:L → ℝ≥0∞}
/-- 把积分化为和式 -/
private theorem intEqIoc2 {δ:ℝ} (hδ:0 < δ) (θ:ℝ) (f:ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k:ℤ, ∫⁻ a in Ioc (θ+k • δ) (θ+(k+1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]
/-- 选取θ满足有界条件 -/
theorem intBd11 {F:ℝ → ℝ≥0∞} (hF:Measurable F) {δ:ℝ} (hδ:0 < δ) :
    ∃ θ, ∫⁻ a, F (θ+δ * ⌈(a-θ)/δ⌉) ≤ ∫⁻ a, F a := by
  have normLePow: ∀ θ, ∫⁻ a, F (θ+δ * ⌈(a-θ)/δ⌉) = (∑' k:ℤ, F (θ+(k+1) • δ))*ENNReal.ofReal δ := fun θ => by
    rw [intEqIoc2 hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ+(k+1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have: ⌈(a-θ)/δ⌉ = k+1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have measGt: ∀ k:ℤ, Measurable fun θ => F (θ+(k+1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean: ∫⁻ θ in Ioc (-δ) 0, ∑' k:ℤ, F (θ+(k+1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (measGt k).aemeasurable, intEqIoc2 hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0+k • δ) (0+(k+1) • δ)).indicator F) ((k+1) • δ)]
    refine lintegral_congr fun θ => ?_
    have:θ+(k+1) • δ ∈ Ioc (0+k • δ) (0+(k+1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have intE:volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos:ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (intE ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k:ℤ, F (θ+(k+1) • δ)) (Measurable.tsum measGt).aemeasurable
  rw [setLAverage_eq, mean, intE, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (normLePow θ).trans_le hθ⟩
namespace BotTopLiminf
variable (h:BotTopLiminf ε)
include h
/-- 用liminf控制ε T -/
theorem liminfBd {ι:Type*} {l:Filter ι} {S:ι → L} {T:L}
    (lim:Tendsto (fun i => RLat.rkDist (S i) T) l (𝓝 0)):ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := RLat.metSpace (L := L)
  have lim':Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.rankBd2 T c hc)).mono fun _ => le_of_lt)
/-- 证明x.step a可测 -/
theorem msGtStep3 (x:L2F L):Measurable fun a => ε (x.step a) := by
  let _ := RLat.metSpace (L := L)
  borelize L
  have anti:Antitone fun a => val (x.step a) := fun a b e => strictMonotoneLe (x.anti e)
  refine h.rankBd2.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono ?_))
  intro a ha cont
  apply ha
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b)-val (x.step a)| = RLat.rkDist _ _
  rcases le_total a b with e | e
  · rw [RLat.subE3 (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [RLat.supInfCommEq, RLat.subE3 (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]
/-- 由单调性核对suppLeUniv条件 -/
theorem lowerSemicontAux2:LowerSemicontinuous (suppLeUniv ε:L2F L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := strictGtStep lim
  calc suppLeUniv ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.liminfBd ha)
    _ ≤ liminf (fun n => suppLeUniv ε (x (k n))) atTop := lintegral_liminf_le fun n => h.msGtStep3 _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))
/-- 比较suppLeUniv第2参数的影响 -/
theorem lintegralStepLe (A:ℝ≥0) (x:L2F L):suppLeUniv ε (truncate A x) ≤ suppLeUniv ε x := lintegral_mono fun a => by
  simp only [stepE]
  split_ifs <;> simp [h.bot, h.top]
/-- 选取y满足有界条件 -/
theorem exIsEval (x:L2F L) {η:ℝ} (hη:0 < η) :
    ∃ y:L2F L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ suppLeUniv ε y ≤ suppLeUniv ε x := by
  obtain ⟨n, hn⟩ := ((tendstoGtDist2 x).eventually_lt_const (half_pos hη)).exists
  have hm:0 < √(totalRank L)+1 := by positivity
  have hδ:0 < η/2/(√(totalRank L)+1) := by positivity
  obtain ⟨θ, hθ⟩ := intBd11 (h.msGtStep3 x) hδ
  refine ⟨(x.discretize _ θ hδ).truncate n, rangeInlBd x θ hδ n, fun a => ?_, ?_, (h.lintegralStepLe _ _).trans hθ⟩
  · rw [stepE]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.truncate n) ((x.discretize _ θ hδ).truncate n)
  have h₂ := (lipschitzGtLam (L := L) n).dist_le_mul x (x.discretize _ θ hδ)
  have h₃ := distLeMul (θ := θ) hδ x
  have h₄:η/2/(√(totalRank L)+1) * √(totalRank L) ≤ η/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith
end BotTopLiminf
end ValBotLiminfLe
end APF
end
end

/- P.M91024 -/
section
namespace ExpBd.NegRev
open APF RMA
/-- 把APF.RMA.box化为negShift -/
theorem addNegRevEq2 {L:Type*} [CRL L] (u v:L2F L):(APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
end ExpBd.NegRev
end
