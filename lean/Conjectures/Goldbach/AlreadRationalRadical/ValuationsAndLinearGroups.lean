import Conjectures.Goldbach.AlreadRationalRadical.RankLattices

/-! 构造有理函数的赋值，研究特殊线性群的生成元及其表示。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M13674 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace IntgIsMes
/-- 用外延性证max可积 -/
private theorem intgE {μ:Measure ℝ} {g Φ:ℝ → ℝ} (anti:Antitone g) (pos: ∀ t, 0 ≤ g t)
    (tail: ∀ t, μ (Ioi t) = ENNReal.ofReal (g t)) (prim: ∀ a b, ∫ t in a..b, g t = Φ a-Φ b)
    (lim:Tendsto Φ atTop (𝓝 0)) (r:ℝ) :
    Integrable (fun a => max (a-r) 0) μ ∧ ∫ a, max (a-r) 0 ∂μ = Φ r := by
  have part:Tendsto (fun T => ∫ t in (0:ℝ)..T, g (r+t)) atTop (𝓝 (Φ r)) := by
    simp only [intervalIntegral.integral_comp_add_left, prim, add_zero]
    simpa using (lim.comp (tendsto_atTop_add_const_left atTop r tendsto_id)).const_sub (Φ r)
  have hAddEqZero:Antitone fun t => g (r+t) := fun s t h => anti (by linarith)
  have int:IntegrableOn (fun t => g (r+t)) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Φ r) 0 (fun T => (hAddEqZero.intervalIntegrable (b := T)).1)
      tendsto_id (by simpa only [Real.norm_eq_abs, abs_of_nonneg (pos _)] using part)
  have val: ∫ t in Ioi 0, g (r+t) = Φ r :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id) part
  have nonneg:0 ≤ᵐ[μ] fun a => max (a-r) 0 := .of_forall fun a => le_max_right _ _
  have cont:Continuous fun a:ℝ => max (a-r) 0 := by fun_prop
  have matBd44: ∫⁻ a, ENNReal.ofReal (max (a-r) 0) ∂μ = ENNReal.ofReal (Φ r) := by
    rw [lintegral_eq_lintegral_meas_lt μ nonneg cont.aemeasurable, ← val,
      ofReal_integral_eq_lintegral_ofReal int (.of_forall fun t => pos _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← tail]
    congr 1
    ext a
    simp [lt_sub_iff_add_lt', (mem_Ioi.1 ht).not_gt]
  refine ⟨⟨cont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nonneg).2 (matBd44 ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nonneg cont.aestronglyMeasurable, matBd44, ENNReal.toReal_ofReal]
  exact val ▸ integral_nonneg fun t => pos _
/-- 使积分与φ b-φ a相等 -/
private theorem valNeZero24 {φ:ℝ → ℝ} (convexIcc:ConvexOn ℝ univ φ): ∃ S:StieltjesFunction ℝ,
    (∀ a b, ∫ t in a..b, S t = φ b-φ a) ∧ ∀ t, φ t-φ (t-1) ≤ S t ∧ S t ≤ φ (t+2)-φ (t+1) := by
  have all: ∀ x:ℝ, x ∈ interior (univ:Set ℝ) := by simp
  have mono:Monotone fun x => derivWithin φ (Ioi x) x := fun x y h =>
    convexIcc.monotoneOn_rightDeriv (all x) (all y) h
  refine ⟨mono.stieltjesFunction, fun a b => ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right ((convexIcc.continuousOn isOpen_univ).mono (subset_univ _))
      (fun x _ => convexIcc.hasDerivWithinAt_rightDeriv_of_mem_interior (all x)) mono.intervalIntegrable]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [mono.countable_not_continuousAt.ae_notMem volume] with x hx _
    exact (not_not.1 hx).continuousWithinAt.rightLim_eq
  · have h₁ := convexIcc.slope_le_leftDeriv_of_mem_interior (mem_univ (t-1)) (all t) (sub_one_lt t)
    rw [slope_def_field, sub_sub_cancel, div_one] at h₁
    exact h₁.trans ((convexIcc.leftDeriv_le_rightDeriv_of_mem_interior (all t)).trans (mono.le_rightLim le_rfl))
  · have h₁ := convexIcc.rightDeriv_le_slope_of_mem_interior (all (t+1)) (mem_univ (t+2)) (by linarith)
    rw [slope_def_field, show t+2-(t+1) = 1 by ring, div_one] at h₁
    exact (mono.rightLim_le (lt_add_one t)).trans h₁
/-- 环化简证S的收敛性 -/
private theorem tendstoGtTop17 {φ S:ℝ → ℝ} (between: ∀ t, φ t-φ (t-1) ≤ S t ∧ S t ≤ φ (t+2)-φ (t+1))
    {l:Filter ℝ} (move: ∀ s, Tendsto (· + s) l l) {n c:ℝ} (lim:Tendsto (fun r => φ r+r*n) l (𝓝 c)) :
    Tendsto S l (𝓝 (-n)) := by
  have step: ∀ s, Tendsto (fun t => φ (t+(s+1))-φ (t+s)) l (𝓝 (-n)) := fun s => by
    have := ((lim.comp (move (s+1))).sub (lim.comp (move s))).sub_const n
    rw [sub_self, zero_sub] at this
    exact this.congr fun t => by simp only [Function.comp]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (step (-1)) (step 1) (fun t => ?_) (fun t => ?_)
  · simpa [sub_eq_add_neg] using (between t).1
  · simpa [one_add_one_eq_two] using (between t).2
/-- 证明a可积 -/
private theorem eNNRealLeBall {μ:Measure ℝ} [IsFiniteMeasure μ] (int: ∀ r, Integrable (fun a => max (a-r) 0) μ) {c:ℝ}
    (lim:Tendsto (fun r => ∫ a, max (a-r) 0 ∂μ+r*μ.real univ) atBot (𝓝 c)) :
    Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c := by
  have cut: ∀ r:ℝ, (fun a => max a r) = fun a => max (a-r) 0+r := fun r => funext fun a => by
    rw [← max_add_add_right, sub_add_cancel, zero_add]
  have isIntIff: ∀ r:ℝ, Integrable (fun a => max a r) μ := fun r => cut r ▸ (int r).add (integrable_const r)
  have down:Tendsto (fun k:ℕ => -(k:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have lim':Tendsto (fun k:ℕ => ∫ a, max a (-(k:ℝ)) ∂μ) atTop (𝓝 c) := by
    refine (lim.comp down).congr fun k => ?_
    rw [cut, integral_add (int _) (integrable_const _), integral_const, smul_eq_mul, mul_comm (μ.real univ)]
    rfl
  have point: ∀ a:ℝ, Tendsto (fun k:ℕ => max a (-(k:ℝ))) atTop (𝓝 a) := fun a =>
    tendsto_const_nhds.congr' ((down.eventually_le_atBot a).mono fun k hk => (max_eq_left hk).symm)
  have abs: ∀ (k:ℕ) (a:ℝ), ‖max a (-(k:ℝ))‖ = 2*max a 0-max a (-(k:ℝ)) := fun k a => by
    have hk: -(k:ℝ) ≤ 0 := neg_nonpos.2 k.cast_nonneg
    rcases le_total a 0 with h | h
    · rw [Real.norm_of_nonpos (max_le h hk), max_eq_right h]; ring
    · rw [max_eq_left (hk.trans h), max_eq_left h, Real.norm_of_nonneg h]; ring
  have fueterPolyaConjectureStatement:Integrable (fun a => a) μ := by
    refine integrable_of_tendsto (.of_forall point) (fun k => (isIntIff _).1) ?_
    have:Tendsto (fun k:ℕ => ∫⁻ a, ‖max a (-(k:ℝ))‖ₑ ∂μ) atTop
        (𝓝 (ENNReal.ofReal (∫ a, 2*max a 0 ∂μ-c))) := by
      refine (ENNReal.tendsto_ofReal (lim'.const_sub _)).congr fun k => ?_
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (isIntIff _), ← integral_sub ((isIntIff 0).const_mul 2) (isIntIff _)]
      simp only [abs]
    rw [this.liminf_eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨fueterPolyaConjectureStatement, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ (fun k => (isIntIff _).1) fueterPolyaConjectureStatement.norm
    (fun k => .of_forall fun a => ?_) (.of_forall point)) lim'⟩
  have hk: -(k:ℝ) ≤ 0 := neg_nonpos.2 k.cast_nonneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨(neg_abs_le a).trans (le_max_left _ _), max_le (le_abs_self a) (hk.trans (abs_nonneg a))⟩
/-- 选取μ满足Integrable -/
theorem univEqReal2 {φ:ℝ → ℝ} (convexIcc:ConvexOn ℝ univ φ) {n c:ℝ} (top:Tendsto φ atTop (𝓝 0))
    (bot:Tendsto (fun r => φ r+r*n) atBot (𝓝 c)): ∃ μ:Measure ℝ, μ univ = ENNReal.ofReal n ∧
      Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c ∧ ∀ r, ∫ a, max (a-r) 0 ∂μ = φ r := by
  obtain ⟨S, prim, between⟩ := valNeZero24 convexIcc
  have hTendstoEqBy_4:Tendsto S atTop (𝓝 0) := by
    simpa using tendstoGtTop17 between (fun s => tendsto_atTop_add_const_right _ s tendsto_id) (n := 0)
      (by simpa using top)
  have hTendstoEqBetween:Tendsto S atBot (𝓝 (-n)) :=
    tendstoGtTop17 between (fun s => tendsto_atBot_add_const_right _ s tendsto_id) bot
  have hn:0 ≤ n := neg_nonpos.1 ((S.mono.le_of_tendsto hTendstoEqBetween 0).trans (S.mono.ge_of_tendsto hTendstoEqBy_4 0))
  have mass:S.measure univ = ENNReal.ofReal n := by rw [S.measure_univ hTendstoEqBetween hTendstoEqBy_4, zero_sub, neg_neg]
  have:IsFiniteMeasure S.measure := ⟨mass ▸ ENNReal.ofReal_lt_top⟩
  have key := intgE (μ := S.measure) (g := fun t => -S t) (Φ := φ) S.mono.neg
    (fun t => neg_nonneg.2 (S.mono.ge_of_tendsto hTendstoEqBy_4 t)) (fun t => by rw [S.measure_Ioi hTendstoEqBy_4, zero_sub])
    (fun a b => by rw [intervalIntegral.integral_neg, prim, neg_sub]) top
  have first := eNNRealLeBall (μ := S.measure) (c := c) (fun r => (key r).1)
    (by simpa only [(key _).2, Measure.real, mass, ENNReal.toReal_ofReal hn] using bot)
  exact ⟨S.measure, mass, first.1, first.2, fun r => (key r).2⟩
/-- 逐点，将积分化为y^2/2 -/
private theorem ioiEqPow {y:ℝ} (hy:0 ≤ y): ∫ r in Ioi 0, max (y-r) 0 = y^2/2 := by
  have e:(fun r => max (y-r) 0) = (Iic y).indicator fun r => y-r := funext fun r => by
    by_cases h:r ≤ y
    · rw [indicator_of_mem (mem_Iic.2 h), max_eq_left (sub_nonneg.2 h)]
    · rw [indicator_of_notMem (mem_Iic.not.2 h), max_eq_right (sub_nonpos.2 (not_le.1 h).le)]
  rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ] {X:Ω → ℝ}
/-- 证明max (X ω-r) 0可积 -/
theorem intgGtVolume (int:Integrable X μ) (r:ℝ):Integrable (fun ω => max (X ω-r) 0) μ :=
  (int.sub (integrable_const r)).pos_part
/-- 环化简证线性组合证积可积 -/
theorem intgEqIoi (measGt:Measurable X) (int:Integrable X μ)
    (conv:IntegrableOn (fun r => ∫ ω, max (X ω-r) 0 ∂μ + ∫ ω, max (-X ω-r) 0 ∂μ) (Ioi 0)) :
    Integrable (fun ω => X ω^2) μ ∧
      ∫ ω, X ω^2 ∂μ = 2 * ∫ r in Ioi 0, (∫ ω, max (X ω-r) 0 ∂μ + ∫ ω, max (-X ω-r) 0 ∂μ) := by
  have both:EqOn (fun r => ∫ ω, max (X ω-r) 0 ∂μ + ∫ ω, max (-X ω-r) 0 ∂μ)
      (fun r => ∫ ω, max (|X ω| - r) 0 ∂μ) (Ioi 0) := fun r hr => by
    have hr:0 < r := hr
    refine (integral_add (intgGtVolume int r) (intgGtVolume int.neg r)).symm.trans
      (integral_congr_ae (.of_forall fun ω => ?_))
    rcases le_total (X ω) 0 with h | h
    · simp only [Pi.neg_apply, abs_of_nonpos h, max_eq_right (show X ω-r ≤ 0 by linarith), zero_add]
    · simp only [Pi.neg_apply, abs_of_nonneg h, max_eq_right (show -X ω-r ≤ 0 by linarith), add_zero]
  have prod:Integrable (fun q:Ω × ℝ => max (|X q.1| - q.2) 0) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2
      ⟨.of_forall fun r => intgGtVolume int.abs r, ?_⟩
    simp only [Real.norm_of_nonneg (le_max_right _ _)]
    exact conv.congr_fun both measurableSet_Ioi
  have mulReal := prod.integral_prod_left
  have swap := integral_integral_swap (f := fun ω r => max (|X ω| - r) 0) prod
  simp only [ioiEqPow (abs_nonneg _), sq_abs] at mulReal swap
  refine ⟨by simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using mulReal.const_mul 2, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi both, ← swap, integral_div]
  ring
/-- 用积控制积分 -/
theorem intLeReal (int:Integrable X μ) (sq:Integrable (fun ω => X ω^2) μ) :
    ∫ ω, |X ω| ∂μ ≤ √(μ.real univ) * √(∫ ω, X ω^2 ∂μ) := by
  have distBd4: ∀ m:ℝ, 0 ≤ μ.real univ*(m*m) + -(2 * ∫ ω, |X ω| ∂μ)*m + ∫ ω, X ω^2 ∂μ := fun m => by
    have h := integral_nonneg (μ := μ) fun ω => sq_nonneg (|X ω| - m)
    have e:(fun ω => (|X ω| - m)^2) = fun ω => (m*m + -(2*m) * |X ω|)+X ω^2 := funext fun ω => by
      rw [← sq_abs (X ω)]; ring
    have lin:Integrable (fun ω => m*m + -(2*m) * |X ω|) μ := (integrable_const _).add (int.abs.const_mul _)
    rw [e, integral_add lin sq,
      integral_add (integrable_const _) (int.abs.const_mul _), integral_const, integral_const_mul] at h
    simp only [smul_eq_mul] at h
    linarith
  have metricStrictBound := discrim_le_zero distBd4
  rw [← Real.sqrt_mul measureReal_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [discrim] at metricStrictBound
  linarith
end IntgIsMes
end APF
end
end

/- P.M05623 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace IntgIsMes
/-- 证明积分的收敛性 -/
theorem tendstoGtMax {μ:Measure ℝ} [IsFiniteMeasure μ] (int:Integrable (fun a => a) μ) (b:ℝ) :
    Tendsto (fun ξ:ℝ => ξ*(∫ a, max (a-(b-ξ⁻¹)) 0 ∂μ - ∫ a, max (a-b) 0 ∂μ)) atTop
      (𝓝 (μ.real (Ici b))) := by
  simp only [← integral_sub (intgGtVolume int _) (intgGtVolume int _), ← integral_const_mul]
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun ξ => ?_) ?_
    (integrable_const 1) (.of_forall fun a => ?_)
  · exact (((intgGtVolume int _).sub (intgGtVolume int _)).const_mul ξ).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    refine .of_forall fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hξ, ← mul_inv_cancel₀ hξ.ne']
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) hξ.le
    rw [show a-(b-ξ⁻¹)-(a-b) = ξ⁻¹ by ring, abs_of_pos (inv_pos.2 hξ)]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h:b ≤ a
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      have := inv_pos.2 hξ
      rw [indicator_of_mem (mem_Ici.2 h), max_eq_left (by linarith), max_eq_left (by linarith),
        show a-(b-ξ⁻¹)-(a-b) = ξ⁻¹ by ring, mul_inv_cancel₀ hξ.ne', Pi.one_apply]
    · have completionE:0 < b-a := sub_pos.2 (not_le.1 h)
      filter_upwards [tendsto_inv_atTop_zero.eventually (gt_mem_nhds completionE)] with ξ hξ
      rw [indicator_of_notMem (mem_Ici.not.2 h), max_eq_right (by linarith), max_eq_right (by linarith), sub_self,
        mul_zero]
/-- 化简得μ=ν -/
theorem mesIciEq2 {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ:Integrable (fun a => a) μ)
    (hν:Integrable (fun a => a) ν) (h: ∀ r, ∫ a, max (a-r) 0 ∂μ = ∫ a, max (a-r) 0 ∂ν):μ = ν :=
  Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 <|
    tendsto_nhds_unique (tendstoGtMax hμ b) (by simpa only [h] using tendstoGtMax hν b)
end IntgIsMes
end APF
end
end

/- P.M81288 -/
section
open MeasureTheory ProbabilityTheory Complex
noncomputable section
namespace APF.IsProbabilityLp
/-- 选取p满足p -/
theorem pow138 {a b c:ℝ} (h: ∀ s t:ℝ, 0 ≤ s^2*a+2*s*t*b+t^2*c) :
    ∃ p q r:ℝ, p^2 = a ∧ p*q = b ∧ q^2+r^2 = c := by
  have ha:0 ≤ a := by simpa using h 1 0
  have hc:0 ≤ c := by simpa using h 0 1
  have hd:b^2 ≤ a*c := by
    have := discrim_le_zero (a := a) (b := 2*b) (c := c) fun s => by linarith [h s 1]
    rw [discrim] at this
    linarith
  rcases ha.eq_or_lt with rfl | ha'
  · have hb:b = 0 := by nlinarith
    exact ⟨0, 0, √c, by simp, by simp [hb], by simp [Real.sq_sqrt hc]⟩
  · have hp: √a ≠ 0 := (Real.sqrt_pos.2 ha').ne'
    have hrestA:0 ≤ c-b^2/a := by
      rw [sub_nonneg, div_le_iff₀ ha']
      linarith
    refine ⟨√a, b / √a, √(c-b^2/a), Real.sq_sqrt ha, mul_div_cancel₀ _ hp, ?_⟩
    rw [div_pow, Real.sq_sqrt ha, Real.sq_sqrt hrestA]
    ring
/-- 化简得L z=L (1,0)*z.1+L (0,1)*z.2 -/
theorem eval64 (L:StrongDual ℝ (ℝ × ℝ)) (z:ℝ × ℝ):L z = L (1, 0)*z.1+L (0, 1)*z.2 := by
  have hz:z = z.1 • ((1, 0):ℝ × ℝ)+z.2 • ((0, 1):ℝ × ℝ) := by simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring
section Moments
variable {μ:Measure (ℝ × ℝ)}
/-- 中心极限中有MemLp L 2 μ -/
theorem memLp5 (h2:MemLp id 2 μ) (L:StrongDual ℝ (ℝ × ℝ)):MemLp L 2 μ :=
  L.comp_memLp' h2
/-- 环化简，把积分化为和 -/
theorem intId17 (h2:MemLp id 2 μ) (s t:ℝ) :
    ∫ z, (s*z.1+t*z.2)^2 ∂μ =
      s^2 * ∫ z, z.1^2 ∂μ+2*s*t * ∫ z, z.1*z.2 ∂μ+t^2 * ∫ z, z.2^2 ∂μ := by
  have h₁:MemLp (fun z:ℝ × ℝ => z.1) 2 μ := memLp5 h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₂:MemLp (fun z:ℝ × ℝ => z.2) 2 μ := memLp5 h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have i₁ := h₁.integrable_sq.const_mul (s^2)
  have i₁₂:Integrable (fun z:ℝ × ℝ => 2*s*t*(z.1*z.2)) μ := (h₁.integrable_mul h₂).const_mul _
  have i₂ := h₂.integrable_sq.const_mul (t^2)
  have i₃:Integrable (fun z:ℝ × ℝ => s^2*z.1^2+2*s*t*(z.1*z.2)) μ := i₁.add i₁₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₁₂,
    ← integral_add i₃ i₂]
  congr with z
  ring
/-- 由单调性得MemLp f 2 μ -/
theorem memLp4 [IsProbabilityMeasure μ] (h2:MemLp id 2 μ) {f:ℝ × ℝ → ℝ} {C:ℝ}
    (hf:Continuous f) (hC: ∀ z, |f z| ≤ C*(1 + ‖z‖)):MemLp f 2 μ := by
  have hsum:MemLp (fun z:ℝ × ℝ => 1 + ‖z‖) 2 μ := (memLp_const (1:ℝ)).add h2.norm
  exact MemLp.mono' (g := fun z => C*(1 + ‖z‖)) (hsum.const_mul C) hf.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hC z))
/-- 用积分控制幂的积分 -/
theorem intBd8 [IsProbabilityMeasure μ] (h2:MemLp id 2 μ) {f:ℝ × ℝ → ℝ} {C:ℝ}
    (hf:Continuous f) (hC: ∀ z, |f z| ≤ C*(1 + ‖z‖)) :
    ∫ z, f z^2 ∂μ ≤ 2*C^2*(1+(∫ z, z.1^2 ∂μ + ∫ z, z.2^2 ∂μ)) := by
  have i₁:Integrable (fun z:ℝ × ℝ => z.1^2) μ :=
    (memLp5 h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_sq
  have i₂:Integrable (fun z:ℝ × ℝ => z.2^2) μ :=
    (memLp5 h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_sq
  have honeA:(1:ℝ) = ∫ _, (1:ℝ) ∂μ := by simp
  have i₃:Integrable (fun z:ℝ × ℝ => z.1^2+z.2^2) μ := i₁.add i₂
  have i₄:Integrable (fun z:ℝ × ℝ => 1+(z.1^2+z.2^2)) μ := (integrable_const _).add i₃
  rw [honeA, ← integral_add i₁ i₂, ← integral_add (integrable_const _) i₃, ← integral_const_mul]
  refine integral_mono (memLp4 h2 hf hC).integrable_sq (i₄.const_mul _) fun z => ?_
  have hz: ‖z‖ ^ 2 ≤ z.1^2+z.2^2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
      linarith [sq_nonneg z.1, sq_nonneg z.2]
  have hf2:f z^2 ≤ C^2*(1 + ‖z‖)^2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
  have hsum:(1 + ‖z‖)^2 ≤ 2*(1+(z.1^2+z.2^2)) := by nlinarith [sq_nonneg (1 - ‖z‖)]
  calc f z^2 ≤ C^2*(2*(1+(z.1^2+z.2^2))) := hf2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg C))
    _ = 2*C^2*(1+(z.1^2+z.2^2)) := by ring
end Moments
section Normal
variable (p q r:ℝ)
/-- 用积定义triA -/
def triA:ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ+r • ContinuousLinearMap.snd ℝ ℝ ℝ)
/-- 按定义，将triA化为和 -/
theorem triEqAdd (z:ℝ × ℝ):triA p q r z = (p*z.1, q*z.1+r*z.2) := rfl
/-- 用映射定义mes5 -/
def mes5:Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (triA p q r)
/-- 为mes5 p q r给出IsGaussian -/
instance:IsGaussian (mes5 p q r) := by
  unfold mes5
  infer_instance
/-- 推出MemLp id 2 (mes5 p q r) -/
theorem memMes:MemLp id 2 (mes5 p q r) := IsGaussian.memLp_two_id
/-- 核验中心极限中的mes5 -/
theorem intEqReal {f:ℝ × ℝ → ℝ} (hf:Continuous f) :
    ∫ z, f z ∂mes5 p q r =
      ∫ z, f (p*z.1, q*z.1+r*z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  integral_map (triA p q r).continuous.aemeasurable hf.aestronglyMeasurable
/-- 把charFunDual化为cexp -/
theorem charEqCexp2 (L:StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = cexp (-((L 1^2:ℝ)/2)) := by
  have hL (x:ℝ):L x = L 1*x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have:charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr with x
    rw [hL x, ofReal_mul]
  rw [this, charFun_gaussianReal]
  simp
/-- 环化简，把charFunDual化为cexp -/
theorem charEqCexp (L:StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (mes5 p q r) L =
      cexp (-(((L (1, 0)*p+L (0, 1)*q)^2+(L (0, 1)*r)^2:ℝ)/2)) := by
  have h₁:((L.comp (triA p q r)).comp (.inl ℝ ℝ ℝ)) 1 = L (1, 0)*p+L (0, 1)*q := by
    simpa [triEqAdd] using eval64 L (p, q)
  have h₂:((L.comp (triA p q r)).comp (.inr ℝ ℝ ℝ)) 1 = L (0, 1)*r := by
    simpa [triEqAdd] using eval64 L (0, r)
  rw [mes5, charFunDual_map, charFunDual_prod, charEqCexp2, charEqCexp2, h₁, h₂,
    ← Complex.exp_add]
  push_cast
  ring_nf
end Normal
end APF.IsProbabilityLp
end
end

/- P.M10944 -/
section
open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace APF.IsProbabilityLp
section charDual2
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν:ℕ → Measure E} {mes22:Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure mes22]
/-- 证明积分的收敛性 -/
theorem tendstoGtTop38
    (h: ∀ L:StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual mes22 L)))
    (g:E →ᵇ ℝ):Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂mes22)) := by
  set e := toEuclidean (E := E)
  have he:Measurable e := e.continuous.measurable
  have hE:TendstoInDistribution (fun _:ℕ => (e:E → _)) atTop e ν mes22 := by
    refine .of_tendsto_charFun (fun _ => he.aemeasurable) he.aemeasurable fun t => ?_
    have hmapAux (ρ:Measure E):charFun (ρ.map e) t =
        charFunDual ρ ((InnerProductSpace.toDualMap ℝ _ t).comp (e:E →L[ℝ] _)) := by
      rw [charFun_eq_charFunDual_toDualMap, ← charFunDual_map]
      rfl
    simpa only [hmapAux] using h _
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hE.tendsto
    (g.compContinuous ⟨e.symm, e.symm.continuous⟩)
  have hback (ρ:Measure E) :
      ∫ y, (g.compContinuous ⟨e.symm, e.symm.continuous⟩) y ∂ρ.map e = ∫ z, g z ∂ρ := by
    rw [integral_map he.aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
    simp
  simpa only [ProbabilityMeasure.coe_mk, hback] using hw
end charDual2
section charDual
/-- 取evRange为max (-R) (min R a) -/
def evRange (R a:ℝ):ℝ := max (-R) (min R a)
/-- 线性组合得|evRange R a|≤R -/
theorem rBd20 {R:ℝ} (hR:0 ≤ R) (a:ℝ): |evRange R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
/-- 分情形得|a-evRange R a|≤a^2/R -/
theorem subLePow2 {R:ℝ} (hR:0 < R) (a:ℝ): |a-evRange R a| ≤ a^2/R := by
  rw [le_div_iff₀ hR, evRange]
  rcases le_total a R with h | h
  · rcases le_total (-R) a with h' | h'
    · rw [min_eq_right h, max_eq_right h', sub_self, abs_zero, zero_mul]
      positivity
    · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith)]
      nlinarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
variable {E:Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f:E → ℝ}
/-- 给出ofNormCont的取值规则 -/
def ofNormCont (hf:Continuous f) {R:ℝ} (hR:0 ≤ R):E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => evRange R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => rBd20 hR (f z)
/-- 以积分估计积分差的绝对值 -/
theorem intIntg (hf:Continuous f) {R:ℝ} (hR:0 < R) (ρ:Measure E)
    [IsProbabilityMeasure ρ] (h2:MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, ofNormCont hf hR.le z ∂ρ| ≤ (∫ z, f z^2 ∂ρ)/R := by
  rw [← integral_sub (h2.integrable one_le_two) (BoundedContinuousFunction.integrable ρ _), ← integral_div,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (h2.integrable_sq.div_const R) (ae_of_all _ fun z => subLePow2 hR (f z))
/-- 证明积分的收敛性 -/
theorem tendstoGtTop35 {ν:ℕ → Measure E} {mes22:Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure mes22]
    (hw: ∀ g:E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂mes22)))
    (hf:Continuous f) (h2: ∀ i, MemLp f 2 (ν i)) (memLp10:MemLp f 2 mes22) {B:ℝ}
    (hB: ∀ i, ∫ z, f z^2 ∂ν i ≤ B):Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z ∂mes22)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set B₀ := ∫ z, f z^2 ∂mes22
  have hlim:Tendsto (fun R:ℝ => (B+B₀)/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨R, hValueNonneg_84, hR⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0)).exists
  filter_upwards [Metric.tendsto_nhds.1 (hw (ofNormCont hf hR.le)) _ (half_pos hε)] with i hi
  have h₁ := (intIntg hf hR (ν i) (h2 i)).trans (div_le_div_of_nonneg_right (hB i) hR.le)
  have h₀ := intIntg hf hR mes22 memLp10
  rw [add_div] at hValueNonneg_84
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₀ h₁
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, hi.1, hi.2]
end charDual
end APF.IsProbabilityLp
end
end

/- P.M52418 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {I:Type*}
/-- 要求规定测试函数积分收敛 -/
def ContTendsto (μ:I → Measure E) (l:Filter I) (γ:Measure E):Prop :=
  ∀ f:E → ℝ, Continuous f → ∀ B, (∀ p, |f p| ≤ B) → Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ))
/-- 由单调性证f μ可积 -/
theorem intg6 {μ:Measure E} [IsFiniteMeasure μ] {f:E → ℝ} (hf:Continuous f) {B:ℝ}
    (hB: ∀ p, |f p| ≤ B):Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
omit [BorelSpace E] in
/-- 用积分控制补集 -/
theorem realLeInt {μ:Measure E} [IsFiniteMeasure μ] (int:Integrable (fun p => ‖p‖ ^ 2) μ)
    {R:ℝ} (hR:0 < R):μ.real (Metric.closedBall 0 R)ᶜ ≤ (∫ p, ‖p‖ ^ 2 ∂μ)/R^2 := by
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg R))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => sq_nonneg ‖p‖) int (R^2))
  have:R < ‖p‖ := by simpa using hp
  exact pow_le_pow_left₀ hR.le this.le 2
/-- 选取γ满足IsFiniteMeasure -/
theorem exMesIsMes [ProperSpace E] (𝒰:Ultrafilter I) (μ:I → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (int: ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) {C M:ℝ} (hC: ∀ᶠ i in (𝒰:Filter I), (μ i).real univ ≤ C)
    (hM: ∀ᶠ i in (𝒰:Filter I), ∫ p, ‖p‖ ^ 2 ∂μ i ≤ M) :
    ∃ γ:Measure E, IsFiniteMeasure γ ∧ ContTendsto μ 𝒰 γ := by
  let ν:I → FiniteMeasure E := fun i => ⟨μ i, inferInstance⟩
  have lim:Tendsto (fun n:ℕ => (M/((n:ℝ)+1)^2).toNNReal) atTop (𝓝 0) := by
    rw [← Real.toNNReal_zero]
    refine (continuous_real_toNNReal.tendsto 0).comp (Tendsto.const_div_atTop ?_ M)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have existsValuationSubringAlgebraMap := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := E) C.toNNReal lim
    (K := fun n => Metric.closedBall 0 ((n:ℝ)+1)) (fun n => isCompact_closedBall _ _) (Or.inl inferInstance)
  obtain ⟨γ, -, hγ⟩ := existsValuationSubringAlgebraMap.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.2 ((hC.and hM).mono fun i hi =>
    ⟨NNReal.coe_le_coe.1 (hi.1.trans (Real.le_coe_toNNReal C)), fun n => NNReal.coe_le_coe.1 <|
      ((realLeInt (int i) (by positivity)).trans
        (div_le_div_of_nonneg_right hi.2 (sq_nonneg _))).trans (Real.le_coe_toNNReal _)⟩))
  refine ⟨γ, inferInstance, fun f hf B hB => ?_⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hγ
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)
variable {μ:I → Measure E} [∀ i, IsFiniteMeasure (μ i)] {l:Filter I} [l.NeBot] {γ:Measure E}
  [IsFiniteMeasure γ]
/-- 由单调性证g可积 -/
theorem ContTendsto.tailLeReal (h:ContTendsto μ l γ) {g:E → ℝ} (hg:Continuous g) (h0: ∀ p, 0 ≤ g p)
    (int: ∀ i, Integrable g (μ i)) {M:ℝ} (hM: ∀ᶠ i in l, ∫ p, g p ∂μ i ≤ M) :
    Integrable g γ ∧ ∫ p, g p ∂γ ≤ M := by
  have cont: ∀ n:ℕ, Continuous fun p => min (g p) n := fun n => by fun_prop
  have bound: ∀ (n:ℕ) p, |min (g p) n| ≤ n := fun n p => by
    rw [abs_of_nonneg (le_min (h0 p) n.cast_nonneg)]; exact min_le_right _ _
  have le: ∀ n:ℕ, ∫ p, min (g p) n ∂γ ≤ M := fun n => le_of_tendsto (h _ (cont n) n (bound n))
    (hM.mono fun i hi => (integral_mono (intg6 (cont n) (bound n)) (int i)
      fun p => min_le_left _ _).trans hi)
  have hM0Aux:0 ≤ M := le_trans (integral_nonneg fun p => le_min (h0 p) (Nat.cast_nonneg 0)) (le 0)
  have lim:Tendsto (fun n:ℕ => ∫⁻ p, ENNReal.ofReal (min (g p) n) ∂γ) atTop
      (𝓝 (∫⁻ p, ENNReal.ofReal (g p) ∂γ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (cont n).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun p m n hmn => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn)))
      (ae_of_all _ fun p => tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (g p)] with n hn
    rw [min_eq_left hn]
  have key: ∫⁻ p, ENNReal.ofReal (g p) ∂γ ≤ ENNReal.ofReal M := le_of_tendsto' lim fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (intg6 (cont n) (bound n))
      (ae_of_all _ fun p => le_min (h0 p) n.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (le n)
  have hIntegrableGtNorm:Integrable g γ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrableGtNorm (ae_of_all _ h0)] at key
  exact ⟨hIntegrableGtNorm, (ENNReal.ofReal_le_ofReal_iff hM0Aux).1 key⟩
/-- 取evalA2为max (‖p‖-A) 0^2 -/
def evalA2 (A:ℝ) (p:E):ℝ := max (‖p‖ - A) 0^2
omit [MeasurableSpace E] [BorelSpace E] in
/-- 展开证evalA2连续 -/
theorem contEval (A:ℝ):Continuous (evalA2 A:E → ℝ) := by unfold evalA2; fun_prop
omit [MeasurableSpace E] [BorelSpace E] in
/-- 推出‖p‖^2≤2*A^2+2*evalA2 A p -/
theorem normLeEval2 (A:ℝ) (p:E): ‖p‖ ^ 2 ≤ 2*A^2+2*evalA2 A p := by
  have h: ‖p‖ ≤ A+max (‖p‖ - A) 0 := by linarith [le_max_left (‖p‖ - A) 0]
  have := pow_le_pow_left₀ (norm_nonneg p) h 2
  rw [evalA2]
  nlinarith [sq_nonneg (A-max (‖p‖ - A) 0)]
omit [MeasurableSpace E] [BorelSpace E] in
/-- 推出evalA2 A p≤2*A^2+2*‖p‖^2 -/
theorem evalLeRange (A:ℝ) (p:E):evalA2 A p ≤ 2*A^2+2 * ‖p‖ ^ 2 := by
  rw [evalA2]
  rcases le_total (‖p‖ - A) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (A + ‖p‖)]
/-- 由单调性证f ν可积 -/
theorem intg4 {ν:Measure E} [IsFiniteMeasure ν] (int:Integrable (fun p => ‖p‖ ^ 2) ν)
    {f:E → ℝ} (hf:Continuous f) {K K':ℝ} (hK: ∀ p, |f p| ≤ K+K' * ‖p‖ ^ 2):Integrable f ν :=
  ((integrable_const K).add (int.const_mul K')).mono' hf.aestronglyMeasurable (ae_of_all _ hK)
/-- 点与超平面中(evalA2 A) ν可积 -/
theorem intgEval {ν:Measure E} [IsFiniteMeasure ν] (int:Integrable (fun p => ‖p‖ ^ 2) ν) (A:ℝ) :
    Integrable (evalA2 A) ν :=
  intg4 int (contEval A) fun p => (abs_of_nonneg (sq_nonneg _)).trans_le (evalLeRange A p)
/-- 由integral_add'推得intLeReal2 -/
theorem intLeReal2 {ν:Measure E} [IsFiniteMeasure ν] (int:Integrable (fun p => ‖p‖ ^ 2) ν) (A:ℝ) :
    ∫ p, ‖p‖ ^ 2 ∂ν ≤ 2*A^2*ν.real univ+2 * ∫ p, evalA2 A p ∂ν := by
  have := integral_mono int ((integrable_const (2*A^2)).add ((intgEval int A).const_mul 2))
    (normLeEval2 A)
  rw [integral_add' (integrable_const _) ((intgEval int A).const_mul 2), integral_const,
    integral_const_mul, smul_eq_mul] at this
  linarith
/-- 由integral_sub推得maxMin14 -/
private theorem maxMin14 {ν:Measure E} [IsFiniteMeasure ν] (int:Integrable (fun p => ‖p‖ ^ 2) ν)
    {f:E → ℝ} (hf:Continuous f) {K:ℝ} (hK: ∀ p, |f p| ≤ K*(1 + ‖p‖ ^ 2)) (A:ℝ) :
    |∫ p, f p ∂ν - ∫ p, max (-(K*(1+2*A^2))) (min (K*(1+2*A^2)) (f p)) ∂ν| ≤
      2*K * ∫ p, evalA2 A p ∂ν := by
  have hK0:0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  set T := K*(1+2*A^2) with hT
  have hT0Aux:0 ≤ T := by positivity
  have hIntegrableGt_3:Integrable f ν := intg4 int hf (K := K) (K' := K) fun p => by linarith [hK p]
  have hIsInt27:Integrable (fun p => max (-T) (min T (f p))) ν :=
    intg6 (B := T) (by fun_prop) fun p =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  rw [← integral_sub hIntegrableGt_3 hIsInt27, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hIntegrableGt_3.sub hIsInt27).abs ((intgEval int A).const_mul _)
    fun p => ?_)
  have h₁ := abs_le.1 ((hK p).trans (mul_le_mul_of_nonneg_left (add_le_add_right (normLeEval2 A p) 1) hK0))
  have h₂:0 ≤ K*evalA2 A p := mul_nonneg hK0 (sq_nonneg _)
  simp only [abs_le, max_def, min_def]
  split_ifs <;> constructor <;> nlinarith [h₁.1, h₁.2]
/-- 证明积分的收敛性 -/
theorem ContTendsto.tendstoGtInt2 (h:ContTendsto μ l γ) (int: ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i))
    (hIntegrableGtNorm:Integrable (fun p => ‖p‖ ^ 2) γ) (hU: ∀ ε > 0, ∃ A, ∀ᶠ i in l, ∫ p, evalA2 A p ∂μ i ≤ ε)
    {f:E → ℝ} (hf:Continuous f) {K:ℝ} (hK: ∀ p, |f p| ≤ K*(1 + ‖p‖ ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ)) := by
  have hK0:0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hU (ε/(8*(K+1))) (by positivity)
  have hγ := (h.tailLeReal (contEval A) (fun p => sq_nonneg _) (fun i => intgEval (int i) A) hA).2
  have small:2*K*(ε/(8*(K+1))) ≤ ε/4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set T := K*(1+2*A^2) with hT
  have hT0Aux:0 ≤ T := by positivity
  have cut := h (fun p => max (-T) (min T (f p))) (by fun_prop) T
    fun p => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  filter_upwards [hA, Metric.tendsto_nhds.1 cut (ε/4) (by positivity)] with i h₁ h₂
  have e₁ := (maxMin14 (int i) hf hK A).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have e₂ := (maxMin14 hIntegrableGtNorm hf hK A).trans (mul_le_mul_of_nonneg_left hγ (by positivity))
  rw [Real.dist_eq, abs_lt] at h₂ ⊢
  rw [abs_le] at e₁ e₂
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, h₂.1, h₂.2]
omit [l.NeBot] in
/-- 选取函数f满足Continuous -/
private theorem contLeReal {F G:Set E} (hF:IsClosed F) (hG:IsOpen G) (h:F ⊆ G) :
    ∃ f:E → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧ ∀ (ν:Measure E) [IsFiniteMeasure ν],
      ν.real F ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ ν.real G := by
  obtain ⟨f, f₀, f₁, mem⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 h)
  have bound: ∀ z, |f z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(mem z).1], (mem z).2⟩
  refine ⟨f, f.continuous, bound, fun ν _ => ?_⟩
  have int:Integrable f ν := intg6 f.continuous bound
  constructor
  · rw [← integral_indicator_one hF.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hF.measurableSet) int fun z => ?_
    by_cases hz:z ∈ F
    · rw [indicator_of_mem hz, f₁ hz]
    · rw [indicator_of_notMem hz]; exact (mem z).1
  · rw [← integral_indicator_one hG.measurableSet]
    refine integral_mono int ((integrable_const 1).indicator hG.measurableSet) fun z => ?_
    by_cases hz:z ∈ G
    · rw [indicator_of_mem hz]; exact (mem z).2
    · rw [indicator_of_notMem hz, f₀ hz, Pi.zero_apply]
/-- 点与超平面中有γ.real F≤v -/
theorem ContTendsto.realLeV (h:ContTendsto μ l γ) {F G:Set E} (hF:IsClosed F) (hG:IsOpen G)
    (hFG:F ⊆ G):(∀ v, Tendsto (fun i => (μ i).real F) l (𝓝 v) → v ≤ γ.real G) ∧
      ∀ (g:I → ℝ) v, Tendsto g l (𝓝 v) → (∀ i, (μ i).real G ≤ g i) → γ.real F ≤ v := by
  obtain ⟨f, cont, bound, between⟩ := contLeReal hF hG hFG
  exact ⟨fun v hvAux => (le_of_tendsto_of_tendsto' hvAux (h f cont 1 bound) fun i => (between (μ i)).1).trans (between γ).2,
    fun g v hvAux hg => (between γ).1.trans
      (le_of_tendsto_of_tendsto' (h f cont 1 bound) hvAux fun i => (between (μ i)).2.trans (hg i))⟩
end APF
end
end

/- P.M01480 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open Matrix
section
variable {A:Type} [CommRing A]
/-- 由矩阵给出特殊线性群元 -/
def specGroup3 (α:A):SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
/-- 由矩阵给出特殊线性群元 -/
def specGroup (β:A):SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
/-- 由矩阵给出特殊线性群元 -/
def specGroup2 (t:Aˣ):SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹:Aˣ), 0; 0, t], by simp [det_fin_two]⟩
/-- 改写得g 0 0*g 1 1-g 0 1*g 1 0=1 -/
private theorem mulEqOne86 (g:SpecialLinearGroup (Fin 2) A):g 0 0*g 1 1-g 0 1*g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h
/-- 用外延性得g=k -/
private theorem gEqK {g k:SpecialLinearGroup (Fin 2) A} (h00Aux:g 0 0 = k 0 0) (h01Aux:g 0 1 = k 0 1)
    (h10Aux:g 1 0 = k 1 0) (h11Aux:g 1 1 = k 1 1):g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption
/-- 改写证核对(g*k) i j与和相等 -/
private theorem mulEqAdd44 (g k:SpecialLinearGroup (Fin 2) A) (i j:Fin 2) :
    (g*k) i j = g i 0*k 0 j+g i 1*k 1 j := by
  change (g.1*k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
/-- 按定义得specGroup3 α 0 0=1 -/
@[simp] private theorem one125 (α:A):specGroup3 α 0 0 = 1 := rfl
/-- 按定义得specGroup3 α 0 1=0 -/
@[simp] private theorem valEqZero459 (α:A):specGroup3 α 0 1 = 0 := rfl
/-- 按定义得specGroup3 α 1 0=α -/
@[simp] private theorem specGroupEq2 (α:A):specGroup3 α 1 0 = α := rfl
/-- 按定义得specGroup3 α 1 1=1 -/
@[simp] private theorem one139 (α:A):specGroup3 α 1 1 = 1 := rfl
/-- 按定义得specGroup β 0 0=1 -/
@[simp] private theorem one191 (β:A):specGroup β 0 0 = 1 := rfl
/-- 按定义得specGroup β 0 1=β -/
@[simp] private theorem specGroupEq3 (β:A):specGroup β 0 1 = β := rfl
/-- 按定义得specGroup β 1 0=0 -/
@[simp] private theorem valEqZero512 (β:A):specGroup β 1 0 = 0 := rfl
/-- 按定义得specGroup β 1 1=1 -/
@[simp] private theorem one137 (β:A):specGroup β 1 1 = 1 := rfl
/-- 将specGroup2值化为t⁻¹:Aˣ -/
@[simp] private theorem specGroupEq (t:Aˣ):specGroup2 t 0 0 = (t⁻¹:Aˣ) := rfl
/-- 按定义得specGroup2 t 0 1=0 -/
@[simp] private theorem valEqZero729 (t:Aˣ):specGroup2 t 0 1 = 0 := rfl
/-- 按定义得specGroup2 t 1 0=0 -/
@[simp] private theorem valEqZero488 (t:Aˣ):specGroup2 t 1 0 = 0 := rfl
/-- 按定义得specGroup2 t 1 1=t -/
@[simp] private theorem tE16 (t:Aˣ):specGroup2 t 1 1 = t := rfl
/-- 线性组合，将g化为积 -/
private theorem gEqMul3 (g:SpecialLinearGroup (Fin 2) A) (c':A) (hc:g 1 0*c' = 1) :
    g = specGroup ((g 0 0-1)*c')*specGroup3 (g 1 0)*specGroup ((g 1 1-1)*c') := by
  have hd := mulEqOne86 g
  apply gEqK <;> simp only [mulEqAdd44, one125, valEqZero459, specGroupEq2, one139, one191, specGroupEq3,
    valEqZero512, one137]
  · linear_combination (1-g 0 0)*hc
  · linear_combination (-c')*hd-(g 0 1+(g 0 0-1)*(g 1 1-1)*c')*hc
  · ring
  · linear_combination (1-g 1 1)*hc
/-- 线性组合证闭包为顶元 -/
theorem sgCl [IsLocalRing A] :
    Subgroup.closure (Set.range (specGroup3 (A := A)) ∪ Set.range specGroup) = ⊤ := by
  set H := Subgroup.closure (Set.range (specGroup3 (A := A)) ∪ Set.range specGroup)
  have hl: ∀ α:A, specGroup3 α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu: ∀ β:A, specGroup β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit: ∀ g:SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [gEqMul3 g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum:IsUnit (g 0 0*g 1 1+g 1 0 * -g 0 1) := by
    rw [show g 0 0*g 1 1+g 1 0 * -g 0 1 = 1 by linear_combination mulEqOne86 g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem:specGroup3 ((1-g 1 0)*a')*g ∈ H := by
      apply hunit
      rw [show (specGroup3 ((1-g 1 0)*a')*g) 1 0 = 1 by
        rw [mulEqAdd44, specGroupEq2, one139]
        linear_combination (1-g 1 0)*ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)
/-- 选取t实现g等式 -/
theorem gEqMul (g:SpecialLinearGroup (Fin 2) A) (h:g 1 0 = 0) :
    ∃ (t:Aˣ) (β:A), g = specGroup2 t*specGroup β := by
  have hd:g 0 0*g 1 1 = 1 := by linear_combination mulEqOne86 g+g 0 1*h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1*g 1 1, ?_⟩
  apply gEqK <;> simp only [mulEqAdd44, specGroupEq, valEqZero729, valEqZero488, tE16, one191, specGroupEq3,
    valEqZero512, one137, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1)*hd
  · rw [h]; ring
  · ring
end
/-- 取addLeMax2为u t*v (-t⁻¹)*u t -/
def addLeMax2 {F G:Type} [Field F] [Group G] (u v:F → G) (t:F):G := u t*v (-t⁻¹)*u t
section
variable {F:Type} [Field F]
/-- 验证差满足addLeMax2 -/
private theorem fldSimp2 {t:F} (ht:t ≠ 0) :
    addLeMax2 (specGroup3 (A := F)) specGroup t 0 0 = 0 ∧ addLeMax2 (specGroup3 (A := F)) specGroup t 0 1 = -t⁻¹ ∧
      addLeMax2 (specGroup3 (A := F)) specGroup t 1 0 = t ∧ addLeMax2 (specGroup3 (A := F)) specGroup t 1 1 = 0 := by
  simp only [addLeMax2, mulEqAdd44, one125, valEqZero459, specGroupEq2, one139, one191, specGroupEq3,
    valEqZero512, one137]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
/-- 将逆元写作specGroup2值 -/
theorem mulEqTor (t:Fˣ) :
    addLeMax2 (specGroup3 (A := F)) specGroup t*(addLeMax2 (specGroup3 (A := F)) specGroup 1)⁻¹ = specGroup2 t := by
  obtain ⟨hTNeIsZero, hPowEqBy_30, t10, t11⟩ := fldSimp2 t.ne_zero
  obtain ⟨hFieldSimpOneNeZero_2, hMapDiv6, hSymbol_11, hFieldSimpOneNeZero⟩ := fldSimp2 (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply gEqK <;> simp [mulEqAdd44, hTNeIsZero, hPowEqBy_30, t10, t11, hFieldSimpOneNeZero_2, hMapDiv6, hSymbol_11, hFieldSimpOneNeZero]
/-- 由mulEqAdd44推得fldOneNeZero -/
private theorem fldOneNeZero (a:F) :
    addLeMax2 (specGroup3 (A := F)) specGroup 1*specGroup (-a) = specGroup3 a*addLeMax2 (specGroup3 (A := F)) specGroup 1 := by
  obtain ⟨hFieldSimpOneNeZero_2, hMapDiv6, hSymbol_11, hFieldSimpOneNeZero⟩ := fldSimp2 (one_ne_zero (α := F))
  apply gEqK <;> simp [mulEqAdd44, hFieldSimpOneNeZero_2, hMapDiv6, hSymbol_11, hFieldSimpOneNeZero]
end
/-- 要求SpecGroup含hMulEqPow等字段 -/
private structure SpecGroup {F G:Type} [Field F] [Group G] (u v:F → G):Prop where
  addEqMul_3: ∀ a b, u (a+b) = u a*u b
  hAddEqMul_2: ∀ a b, v (a+b) = v a*v b
  hMulEqPow: ∀ t ≠ 0, ∀ a, addLeMax2 u v t*u a = v (-a/t^2)*addLeMax2 u v t
  hMulEqPow_2: ∀ t ≠ 0, ∀ b, addLeMax2 u v t*v b = u (-(t^2*b))*addLeMax2 u v t
  hMulDistinct: ∀ s ≠ 0, ∀ t ≠ 0, addLeMax2 u v s*(addLeMax2 u v 1)⁻¹*(addLeMax2 u v t*(addLeMax2 u v 1)⁻¹) =
    addLeMax2 u v (s*t)*(addLeMax2 u v 1)⁻¹
/-- 用逆元定义smLeSum -/
private def smLeSum {F G:Type} [Field F] [Group G] (u v:F → G) (t:F):G := addLeMax2 u v t*(addLeMax2 u v 1)⁻¹
/-- 用积定义specGroup5 -/
private def specGroup5 {F G:Type} [Field F] [Group G] (u v:F → G) (g:SpecialLinearGroup (Fin 2) F):G :=
  open Classical in
  if g 1 0 = 0 then smLeSum u v (g 1 1)*v (g 0 1*g 1 1)
  else v (g 0 0/g 1 0)*addLeMax2 u v (g 1 0)*v (g 1 1/g 1 0)
namespace SpecGroup
variable {F G:Type} [Field F] [Group G] {u v:F → G}
/-- 改写得u 0=1 -/
private theorem valLeGam (R:SpecGroup u v):u 0 = 1 := by
  have h := R.addEqMul_3 0 0
  rwa [add_zero, left_eq_mul] at h
/-- 改写得v 0=1 -/
private theorem one158 (R:SpecGroup u v):v 0 = 1 := by
  have h := R.hAddEqMul_2 0 0
  rwa [add_zero, left_eq_mul] at h
/-- 改写得u (-a)=(u a)⁻¹ -/
private theorem eqInvIffEqOneNegCancelEq (R:SpecGroup u v) (a:F):u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.addEqMul_3, neg_add_cancel, R.valLeGam]
/-- 改写得v (-a)=(v a)⁻¹ -/
private theorem eqInvIffEqOneNegCancelEq2 (R:SpecGroup u v) (a:F):v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.hAddEqMul_2, neg_add_cancel, R.one158]
/-- 把addLeMax2的负输入化为求逆 -/
private theorem invNegRootEq (R:SpecGroup u v) (t:F):addLeMax2 u v (-t) = (addLeMax2 u v t)⁻¹ := by
  have flip (a b:G) : (a*b)⁻¹ = b⁻¹*a⁻¹ := by group
  simp only [addLeMax2, inv_neg, R.eqInvIffEqOneNegCancelEq, R.eqInvIffEqOneNegCancelEq2, flip, mul_assoc]
/-- 清分母，将addLeMax2化为积 -/
private theorem mul856 (R:SpecGroup u v) {t:F} (ht:t ≠ 0):addLeMax2 u v t = v (-t⁻¹)*u t*v (-t⁻¹) := by
  have h := R.hMulEqPow t ht t
  rw [show -t/t^2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc addLeMax2 u v t = addLeMax2 u v t*u t*(u t)⁻¹ := by group
    _ = v (-t⁻¹)*addLeMax2 u v t*(u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹)*u t*v (-t⁻¹) := by rw [addLeMax2]; group
/-- 将u化为逆元 -/
private theorem range8 (R:SpecGroup u v) {t:F} (ht:t ≠ 0):u t = v t⁻¹*addLeMax2 u v t*v t⁻¹ := by
  rw [R.mul856 ht, R.eqInvIffEqOneNegCancelEq2]
  group
/-- 由hMulEqPow推得mul799 -/
private theorem mul799 (R:SpecGroup u v) (a:F):addLeMax2 u v 1*u a = v (-a)*addLeMax2 u v 1 := by
  simpa using R.hMulEqPow 1 one_ne_zero a
/-- 由hMulEqPow_2推得mul526 -/
private theorem mul526 (R:SpecGroup u v) (b:F):addLeMax2 u v 1*v b = u (-b)*addLeMax2 u v 1 := by
  simpa using R.hMulEqPow_2 1 one_ne_zero b
/-- 改写证清分母证v保持乘法 -/
private theorem mulEqPow36 (R:SpecGroup u v) {t:F} (ht:t ≠ 0) (β:F) :
    v β*smLeSum u v t = smLeSum u v t*v (β*t^2) := by
  have h₁ := R.hMulEqPow t ht (-(β*t^2))
  have h₂ := R.mul799 (-(β*t^2))
  rw [show - -(β*t^2)/t^2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β*smLeSum u v t = addLeMax2 u v t*u (-(β*t^2))*(addLeMax2 u v 1)⁻¹ := by rw [h₁, smLeSum, mul_assoc]
    _ = smLeSum u v t*(addLeMax2 u v 1*u (-(β*t^2)))*(addLeMax2 u v 1)⁻¹ := by rw [smLeSum]; group
    _ = smLeSum u v t*v (β*t^2) := by rw [h₂]; group
/-- 把积化为逆元 -/
private theorem mul738 (R:SpecGroup u v) {t:F} (ht:t ≠ 0) :
    addLeMax2 u v 1*smLeSum u v t = addLeMax2 u v t⁻¹ := by
  have hu := R.mul799 t
  have hvAux := R.mul526 (-t⁻¹)
  rw [neg_neg] at hvAux
  rw [R.mul856 (inv_ne_zero ht), inv_inv, smLeSum, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc addLeMax2 u v 1*addLeMax2 u v t = addLeMax2 u v 1*u t*v (-t⁻¹)*u t := by simp only [addLeMax2, mul_assoc]
    _ = v (-t)*(addLeMax2 u v 1*v (-t⁻¹))*u t := by rw [hu]; group
    _ = v (-t)*u t⁻¹*(addLeMax2 u v 1*u t) := by rw [hvAux]; group
    _ = v (-t)*u t⁻¹*v (-t)*addLeMax2 u v 1 := by rw [hu]; group
/-- 将积写作addLeMax2值 -/
private theorem mul575 (R:SpecGroup u v) {s t:F} (hs:s ≠ 0) (ht:t ≠ 0) :
    addLeMax2 u v s*smLeSum u v t = addLeMax2 u v (s*t⁻¹) := by
  have h := R.hMulDistinct s hs t⁻¹ (inv_ne_zero ht)
  calc addLeMax2 u v s*smLeSum u v t = addLeMax2 u v s*(addLeMax2 u v 1)⁻¹*(addLeMax2 u v 1*smLeSum u v t) := by group
    _ = addLeMax2 u v s*(addLeMax2 u v 1)⁻¹*(addLeMax2 u v t⁻¹*(addLeMax2 u v 1)⁻¹)*addLeMax2 u v 1 := by
      rw [R.mul738 ht]; group
    _ = addLeMax2 u v (s*t⁻¹) := by rw [h]; group
/-- 将积写作smLeSum值 -/
private theorem mul672 (R:SpecGroup u v) {t:F} (ht:t ≠ 0) :
    addLeMax2 u v 1*addLeMax2 u v t = smLeSum u v (-t⁻¹) := by
  have hneg:(-1:F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hAbsNeg:addLeMax2 u v (-1) = (addLeMax2 u v 1)⁻¹ := R.invNegRootEq 1
  have cardBaseChange := R.hMulDistinct (-1) hneg (-1) hneg
  rw [hAbsNeg, neg_mul_neg, one_mul, mul_inv_cancel] at cardBaseChange
  have hprodA := R.hMulDistinct t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [hAbsNeg, mul_neg_one] at hprodA
  calc addLeMax2 u v 1*addLeMax2 u v t = addLeMax2 u v 1*smLeSum u v t*addLeMax2 u v 1*1 := by rw [smLeSum]; group
    _ = addLeMax2 u v t⁻¹*addLeMax2 u v 1 *
        ((addLeMax2 u v 1)⁻¹*(addLeMax2 u v 1)⁻¹*((addLeMax2 u v 1)⁻¹*(addLeMax2 u v 1)⁻¹)) := by
      rw [R.mul738 ht, cardBaseChange]
    _ = smLeSum u v (-t⁻¹) := by rw [smLeSum, ← hprodA]; group
/-- 将specGroup5化为积 -/
private theorem mul527 {g:SpecialLinearGroup (Fin 2) F} (h:g 1 0 = 0) :
    specGroup5 u v g = smLeSum u v (g 1 1)*v (g 0 1*g 1 1) := ite_eq_left h
/-- 将specGroup5化为积 -/
private theorem mul774 {g:SpecialLinearGroup (Fin 2) F} (h:g 1 0 ≠ 0) :
    specGroup5 u v g = v (g 0 0/g 1 0)*addLeMax2 u v (g 1 0)*v (g 1 1/g 1 0) := ite_eq_right h
/-- 将specGroup5值化为v b -/
private theorem mulEq3 (b:F):specGroup5 u v (specGroup b) = v b := by
  rw [mul527 (valEqZero512 b)]
  simp [smLeSum]
/-- 化简得specGroup5 u v 1=1 -/
private theorem one155 (R:SpecGroup u v):specGroup5 u v 1 = 1 := by
  have h:(1:SpecialLinearGroup (Fin 2) F) = specGroup 0 := by apply gEqK <;> simp
  rw [h, mulEq3, R.one158]
/-- 把specGroup5化为addLeMax2 -/
private theorem fldOneNeZeroEq (R:SpecGroup u v):specGroup5 u v (addLeMax2 specGroup3 specGroup 1) = addLeMax2 u v 1 := by
  obtain ⟨hFieldSimpOneNeZero_2, -, hSymbol_11, hFieldSimpOneNeZero⟩ := fldSimp2 (one_ne_zero (α := F))
  rw [mul774 (by rw [hSymbol_11]; exact one_ne_zero), hFieldSimpOneNeZero_2, hSymbol_11, hFieldSimpOneNeZero]
  simp [R.one158]
/-- 分类，将specGroup5化为积 -/
private theorem mul577 (R:SpecGroup u v) (β:F) (g:SpecialLinearGroup (Fin 2) F) :
    specGroup5 u v (specGroup β*g) = v β*specGroup5 u v g := by
  have mul22:(specGroup β*g) 0 0 = g 0 0+β*g 1 0 := by simp [mulEqAdd44]
  have hPermE:(specGroup β*g) 0 1 = g 0 1+β*g 1 1 := by simp [mulEqAdd44]
  have subNeZero:(specGroup β*g) 1 0 = g 1 0 := by simp [mulEqAdd44]
  have e11:(specGroup β*g) 1 1 = g 1 1 := by simp [mulEqAdd44]
  by_cases hc:g 1 0 = 0
  · have hd:g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using mulEqOne86 g
    rw [mul527 hc, mul527 (subNeZero.trans hc), hPermE, e11, ← mul_assoc, R.mulEqPow36 hd, mul_assoc,
      ← R.hAddEqMul_2]
    congr 2
    ring
  · rw [mul774 hc, mul774 (subNeZero ▸ hc), mul22, subNeZero, e11, ← mul_assoc, ← mul_assoc, ← R.hAddEqMul_2]
    congr 3
    field_simp
    ring
/-- 分类，将specGroup5化为积 -/
private theorem mul645 (R:SpecGroup u v) (g:SpecialLinearGroup (Fin 2) F) :
    specGroup5 u v (addLeMax2 specGroup3 specGroup 1*g) = addLeMax2 u v 1*specGroup5 u v g := by
  obtain ⟨hFieldSimpOneNeZero_2, hMapDiv6, hSymbol_11, hFieldSimpOneNeZero⟩ := fldSimp2 (one_ne_zero (α := F))
  set W:SpecialLinearGroup (Fin 2) F := addLeMax2 specGroup3 specGroup 1
  have mul22:(W*g) 0 0 = -g 1 0 := by simp [mulEqAdd44, hFieldSimpOneNeZero_2, hMapDiv6]
  have hPermE:(W*g) 0 1 = -g 1 1 := by simp [mulEqAdd44, hFieldSimpOneNeZero_2, hMapDiv6]
  have subNeZero:(W*g) 1 0 = g 0 0 := by simp [mulEqAdd44, hSymbol_11, hFieldSimpOneNeZero]
  have e11:(W*g) 1 1 = g 0 1 := by simp [mulEqAdd44, hSymbol_11, hFieldSimpOneNeZero]
  have hdetAux := mulEqOne86 g
  by_cases hc:g 1 0 = 0
  ·
    have sumBound:g 0 0*g 1 1 = 1 := by linear_combination hdetAux+g 0 1*hc
    have hd:g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one sumBound
    have ha:g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left sumBound
    rw [mul527 hc, mul774 (subNeZero ▸ left_ne_zero_of_mul_eq_one sumBound), mul22, subNeZero, e11, hc, neg_zero,
      zero_div, R.one158, one_mul, ← mul_assoc, R.mul738 hd, ha, div_inv_eq_mul]
  by_cases ha:g 0 0 = 0
  ·
    have hb:g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -hdetAux+g 1 1*ha
    rw [mul774 hc, mul527 (subNeZero.trans ha), hPermE, e11, ha, zero_div, R.one158, one_mul, ← mul_assoc,
      R.mul672 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs: -(g 0 0/g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht: -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft:(-(g 0 0/g 1 0))⁻¹ = -g 1 0/g 0 0 := by field_simp
    have hmid: -(g 0 0/g 1 0)*(-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright: -g 1 0/g 0 0*(-(g 1 0)⁻¹)^2+g 1 1/g 1 0 = g 0 1/g 0 0 := by
      field_simp
      linear_combination hdetAux
    rw [mul774 hc, mul774 (subNeZero ▸ ha), mul22, subNeZero, e11]
    symm
    calc addLeMax2 u v 1*(v (g 0 0/g 1 0)*addLeMax2 u v (g 1 0)*v (g 1 1/g 1 0))
        = addLeMax2 u v 1*v (g 0 0/g 1 0)*addLeMax2 u v (g 1 0)*v (g 1 1/g 1 0) := by group
      _ = u (-(g 0 0/g 1 0))*(addLeMax2 u v 1*addLeMax2 u v (g 1 0))*v (g 1 1/g 1 0) := by
        rw [R.mul526]; group
      _ = v (-g 1 0/g 0 0)*addLeMax2 u v (-(g 0 0/g 1 0))*(v (-g 1 0/g 0 0)*smLeSum u v (-(g 1 0)⁻¹)) *
          v (g 1 1/g 1 0) := by
        rw [R.range8 hs, R.mul672 hc, hleft]; group
      _ = v (-g 1 0/g 0 0)*(addLeMax2 u v (-(g 0 0/g 1 0))*smLeSum u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0/g 0 0*(-(g 1 0)⁻¹)^2)*v (g 1 1/g 1 0)) := by
        rw [R.mulEqPow36 ht]; group
      _ = v (-g 1 0/g 0 0)*addLeMax2 u v (g 0 0)*v (g 0 1/g 0 0) := by
        rw [R.mul575 hs ht, hmid, ← R.hAddEqMul_2, hright]
/-- 由carrier和g构造multipliersA -/
private def multipliersA (R:SpecGroup u v):Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, specGroup5 u v (x*g) = specGroup5 u v x*specGroup5 u v g}
  one_mem' g := by rw [one_mul, R.one155, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹*g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.one155] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
/-- 证明specGroup5保持乘法 -/
private theorem mul745 (R:SpecGroup u v) (x g:SpecialLinearGroup (Fin 2) F) :
    specGroup5 u v (x*g) = specGroup5 u v x*specGroup5 u v g := by
  have hLogBd50: ∀ β:F, specGroup β ∈ R.multipliersA := fun β g => by
    rw [R.mul577, mulEq3]
  have hMultipliers2:addLeMax2 specGroup3 specGroup (1:F) ∈ R.multipliersA := fun g => by
    rw [R.mul645, R.fldOneNeZeroEq]
  have hlowerA: ∀ a:F, specGroup3 a ∈ R.multipliersA := fun a => by
    rw [← R.multipliersA.mul_mem_cancel_right hMultipliers2, ← fldOneNeZero]
    exact R.multipliersA.mul_mem hMultipliers2 (hLogBd50 _)
  have htop: ⊤ ≤ R.multipliersA := by
    rw [← sgCl, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [hlowerA a, hLogBd50 b]
  exact htop (Subgroup.mem_top x) g
/-- 将specGroup5值化为u a -/
private theorem mulNegNegEq (R:SpecGroup u v) (a:F):specGroup5 u v (specGroup3 a) = u a := by
  have h := congrArg (specGroup5 u v) (fldOneNeZero a)
  rw [R.mul745, R.mul745, R.fldOneNeZeroEq, mulEq3, R.mul526, neg_neg] at h
  exact (mul_right_cancel h).symm
end SpecGroup
/-- 在点与超平面中选取ρ -/
theorem exSpecGroup {F G:Type} [Field F] [Group G] (u v:F → G) (hu: ∀ a b, u (a+b) = u a*u b)
    (hvAux: ∀ a b, v (a+b) = v a*v b)
    (h₁: ∀ t ≠ 0, ∀ a, addLeMax2 u v t*u a = v (-a/t^2)*addLeMax2 u v t)
    (h₂: ∀ t ≠ 0, ∀ b, addLeMax2 u v t*v b = u (-(t^2*b))*addLeMax2 u v t)
    (h₃: ∀ s ≠ 0, ∀ t ≠ 0, addLeMax2 u v s*(addLeMax2 u v 1)⁻¹*(addLeMax2 u v t*(addLeMax2 u v 1)⁻¹) =
      addLeMax2 u v (s*t)*(addLeMax2 u v 1)⁻¹) :
    ∃ ρ:SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (specGroup3 a) = u a) ∧ ∀ b, ρ (specGroup b) = v b :=
  have R:SpecGroup u v := ⟨hu, hvAux, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (specGroup5 u v) R.mul745, R.mulNegNegEq, SpecGroup.mulEq3⟩
end APF.ResGeo
end
end

/- P.M07698 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.ContractNeg
variable {K:Type} [Field K]
/-- 点与超平面中denom非零 -/
theorem algNeZero15 {c:K} (p:K[X]) {q:K[X]} (hq:q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p/algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)
/-- 用algNeZero15推出r.denom.eval -/
theorem denomNe (c:K) (r:RatFunc K):r.denom.eval c ≠ 0 ∨ r⁻¹.denom.eval c ≠ 0 := by
  by_cases h:r.denom.eval c = 0
  · right
    have hn:r.num.eval c ≠ 0 := by
      intro hn
      obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
      have := congrArg (eval c) hab
      simp [h, hn] at this
    rw [← r.num_div_denom, inv_div]
    exact algNeZero15 _ hn
  · exact Or.inl h
/-- 用条件集定义valFunc2 -/
def valFunc2 (c:K):ValuationSubring (RatFunc K) := {
  carrier := {r | r.denom.eval c ≠ 0}
  mul_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  one_mem' := by simp, add_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have := algNeZero15 (-a.num) ha
    rwa [map_neg, neg_div, a.num_div_denom] at this
  mem_or_inv_mem' := denomNe c }
/-- 取整次数非正的有理函数 -/
def valFunc (K:Type) [Field K]:ValuationSubring (RatFunc K) := {
  carrier := {r | r.intDegree ≤ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁:a = 0
    · simp [h₁]
    by_cases h₂:b = 0
    · simp [h₂]
    rw [RatFunc.intDegree_mul h₁ h₂]
    omega
  one_mem' := by simp, add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁:a+b = 0
    · simp [h₁]
    by_cases h₂:b = 0
    · simpa [h₂] using ha
    exact (RatFunc.intDegree_add_le h₁).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [RatFunc.intDegree_neg] using ha
  mem_or_inv_mem' r := by
    simp only [Set.mem_ofPred_eq, RatFunc.intDegree_inv]
    omega }
/-- 由s.elim构造idealAdj -/
def idealAdj (s:OnePoint K):ValuationSubring (RatFunc K) := s.elim (valFunc K) valFunc2
/-- 对s归纳证属于idealAdj的判据 -/
theorem elimIff6 {s:OnePoint K} {r:RatFunc K} :
    r ∈ idealAdj s ↔ s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0 := by
  induction s using OnePoint.rec <;> exact Iff.rfl
/-- 按定义证属于idealAdj的判据 -/
theorem oneIffDenom {c:K} {r:RatFunc K}:r ∈ idealAdj (c:OnePoint K) ↔ r.denom.eval c ≠ 0 := Iff.rfl
/-- 对s归纳得RatFunc.C a∈idealAdj s -/
theorem ratFuncMem5 (s:OnePoint K) (a:K):RatFunc.C a ∈ idealAdj s := by
  rw [elimIff6]
  induction s using OnePoint.rec <;> simp
/-- 化简证RatFunc.X属于idealAdj -/
theorem ratOnePt3 (c:K):(RatFunc.X:RatFunc K) ∈ idealAdj (c:OnePoint K) := by
  simp [oneIffDenom]
/-- 改写得a•r∈idealAdj s -/
theorem ratEqMulMem {s:OnePoint K} (a:K) {r:RatFunc K} (hr:r ∈ idealAdj s):a • r ∈ idealAdj s := by
  rw [RatFunc.smul_eq_C_mul]
  exact mul_mem (ratFuncMem5 s a) hr
/-- 由r和b构造ev -/
def ev (c:K):idealAdj (c:OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2
/-- 按定义，把ev c r化为求值 -/
theorem dep2 {c:K} (r:idealAdj (c:OnePoint K)):ev c r = RatFunc.eval (RingHom.id K) c r.1 := rfl
/-- 选取r实现r.1等式 -/
theorem evalEqZero17 {c:K} (r:idealAdj (c:OnePoint K)) :
    ∃ r' ∈ idealAdj (c:OnePoint K), r.1 = RatFunc.C (ev c r)+(RatFunc.X-RatFunc.C c)*r' := by
  obtain ⟨r, hr⟩ := r
  have hd:r.denom.eval c ≠ 0 := hr
  set v := ev c ⟨r, hr⟩ with hvAux
  have oneLeExpExp:(r.num-C v*r.denom).IsRoot c := by
    have:v = r.num.eval c/r.denom.eval c := rfl
    simp [IsRoot, this, hd]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 oneLeExpExp
  refine ⟨_, algNeZero15 q hd, ?_⟩
  have h0:algebraMap K[X] (RatFunc K) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hq
  simp only [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at h1
  rw [← mul_div_assoc, ← h1, sub_div, mul_div_assoc, div_self h0, r.num_div_denom]
  ring
/-- 用外延性得a=0 -/
theorem aEqZero11 {c a:K} {r:RatFunc K} (hr:r ∈ idealAdj (c:OnePoint K))
    (h:RatFunc.C a = (RatFunc.X-RatFunc.C c)*r):a = 0 := by
  have h':(⟨_, ratFuncMem5 _ a⟩:idealAdj (c:OnePoint K)) = (⟨_, ratOnePt3 c⟩-⟨_, ratFuncMem5 _ c⟩)*⟨r, hr⟩ :=
    Subtype.ext h
  have := congrArg (ev c) h'
  rw [map_mul, map_sub] at this
  simpa [dep2] using this
end APF.ResGeo.ContractNeg
end
end

/- P.M39168 -/
section
open scoped TensorProduct
noncomputable section
namespace APF.ResGeo.ContractNeg
variable {K:Type} [Field K] {A:Type} [Ring A] [Algebra K A]
variable {P R:Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]
/-- 要求p=0 -/
def SmLiftH (K P:Type) [Field K] [CommRing P] [Algebra K P]:Prop :=
  ∀ p:P, (∀ φ:P →ₐ[K] K, φ p = 0) → p = 0
/-- 用映射定义push -/
def push (A:Type) [Ring A] [Algebra K A] (φ:P →ₐ[K] R):P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)
/-- 将push值化为φ p ⊗ₜ a -/
@[simp] theorem pushE3 (φ:P →ₐ[K] R) (p:P) (a:A):push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl
section Contract
variable {M:Type} [AddCommGroup M] [Module K M]
/-- 用复合定义signType2 -/
def signType2 (P:Type) [CommRing P] [Algebra K P] (f:Module.Dual K M):P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f
/-- 把纯张量的像写成数乘 -/
@[simp] theorem signTypeE2 (f:Module.Dual K M) (p:P) (x:M):signType2 P f (p ⊗ₜ x) = f x • p := by
  simp [signType2]
/-- 对z归纳得z=0 -/
theorem zEqZero9 {z:P ⊗[K] M} (h: ∀ f:Module.Dual K M, signType2 P f z = 0):z = 0 := by
  let b := Module.Basis.ofVectorSpace K M
  have key: ∀ (z:P ⊗[K] M) i, (Algebra.TensorProduct.basis P b).repr z i = signType2 P (b.coord i) z := by
    intro z i
    induction z using TensorProduct.inductionOn with
    | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  apply (Algebra.TensorProduct.basis P b).repr.injective
  ext i
  rw [key, h]
  simp
end Contract
/-- 对z归纳证signType2与φ换序 -/
theorem push10 (φ:P →ₐ[K] R) (f:Module.Dual K A) (z:P ⊗[K] A) :
    signType2 R f (push A φ z) = φ (signType2 P f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p x => simp
  | add x y hx hy => simp [hx, hy]
/-- 改写得z=z' -/
theorem SmLiftH.ext (hP:SmLiftH K P) {z z':P ⊗[K] A} (h: ∀ φ:P →ₐ[K] K, push A φ z = push A φ z'):z = z' := by
  rw [← sub_eq_zero]
  refine zEqZero9 fun f => hP _ fun φ => ?_
  rw [← push10, map_sub, h, sub_self, map_zero]
/-- 用积定义den -/
def den (K:Type) [Field K]:MvPolynomial (Fin 4) K := MvPolynomial.X 0*MvPolynomial.X 1
/-- 一般位置中den K非零 -/
theorem denNeZero2:den K ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
/-- 对指定元素作局部化 -/
abbrev GeneralPositionA (K:Type) [Field K]:Type := Localization.Away (den K)
/-- 将代数同态延拓到局部化 -/
def val4 (x:Fin 4 → R) (h:IsUnit (x 0*x 1)):GeneralPositionA K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x) (by
    rintro ⟨_, n, rfl⟩
    simpa [den] using h.pow n)
/-- 把代数映射化为代数求值 -/
theorem valEqMvP (x:Fin 4 → R) (h:IsUnit (x 0*x 1)) (p:MvPolynomial (Fin 4) K) :
    val4 x h (algebraMap _ (GeneralPositionA K) p) = MvPolynomial.aeval x p := by
  simp [val4]
/-- 推出SmLiftH K (GeneralPositionA K) -/
theorem haveZero2 [Infinite K]:SmLiftH K (GeneralPositionA K) := by
  intro z hz
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (Submonoid.powers (den K)) z
  have hp:p*den K = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx:x 0*x 1 = 0
    · simp [den, hx]
    · have := congrArg (val4 (K := K) x (IsUnit.mk0 _ hx)) hpq
      rw [map_mul, hz, zero_mul, valEqMvP] at this
      have h0:MvPolynomial.eval x p = 0 := by simpa [MvPolynomial.aeval_eq_eval] using this.symm
      simp [h0]
  have hp0:p = 0 := (mul_eq_zero.1 hp).resolve_right denNeZero2
  rw [hp0, map_zero] at hpq
  exact (IsLocalization.map_units (GeneralPositionA K) q).mul_left_eq_zero.1 hpq
/-- 选取函数φ满足Units.map -/
theorem ncardEqMap (s t:Rˣ) (a b:R): ∃ (φ:GeneralPositionA K →ₐ[K] R) (s' t':(GeneralPositionA K)ˣ) (a' b':GeneralPositionA K),
    Units.map (φ:GeneralPositionA K →* R) s' = s ∧ Units.map (φ:GeneralPositionA K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu:IsUnit (algebraMap (MvPolynomial (Fin 4) K) (GeneralPositionA K) (MvPolynomial.X 0*MvPolynomial.X 1)) :=
    IsLocalization.Away.algebraMap_isUnit (den K)
  rw [map_mul, IsUnit.mul_iff] at hu
  have hx:IsUnit ((![s, t, a, b]:Fin 4 → R) 0*(![s, t, a, b]:Fin 4 → R) 1) := by simp
  refine ⟨val4 _ hx, hu.1.unit, hu.2.unit, algebraMap _ _ (MvPolynomial.X 2:MvPolynomial (Fin 4) K),
    algebraMap _ _ (MvPolynomial.X 3:MvPolynomial (Fin 4) K), ?_, ?_, ?_, ?_⟩
  · ext; simp [valEqMvP]
  · ext; simp [valEqMvP]
  · simp [valEqMvP]
  · simp [valEqMvP]
end APF.ResGeo.ContractNeg
end
end

/- P.M81099 -/
section
open scoped TensorProduct BigOperators
noncomputable section
namespace APF.ResGeo.ContractNeg
open Matrix
variable {K:Type} [Field K] {A:Type} [Ring A] [Algebra K A]
variable {P R:Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]
/-- 用映射定义unitsPush -/
def unitsPush (A:Type) [Ring A] [Algebra K A] (φ:P →ₐ[K] R):(P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ:P ⊗[K] A →* R ⊗[K] A)
/-- 用映射定义const -/
def const (R:Type) [CommRing R] [Algebra K R]:Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight:A →ₐ[K] R ⊗[K] A):A →* R ⊗[K] A)
/-- 展开证核对unitsPush与push相等 -/
@[simp] theorem unitsEqPush (φ:P →ₐ[K] R) (z:(P ⊗[K] A)ˣ):(unitsPush A φ z).1 = push A φ z.1 := rfl
/-- 核对const与(1:R) ⊗ₜ a.1相等 -/
@[simp] theorem algMap75 (a:Aˣ):(const (K := K) R a).1 = (1:R) ⊗ₜ a.1 := rfl
/-- 用外延性得z=z' -/
theorem SmLiftH.zE32 (hP:SmLiftH K P) {z z':(P ⊗[K] A)ˣ} (h: ∀ φ:P →ₐ[K] K, unitsPush A φ z = unitsPush A φ z'):z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))
/-- RangeGroup含N及U -/
structure RangeGroup (K A:Type) [Field K] [Ring A] [Algebra K A] where
  N:ℕ
  U:ℕ → A
  e:K → Aˣ
  toLinRingHom: ∀ a b, e (a+b) = e a*e b
  fderivEqElim: ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a^l • U l
namespace RangeGroup
variable (p:RangeGroup K A)
/-- 取点与超平面中的有限和 -/
def pSEqTeichmuller (α:R):R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α^l) ⊗ₜ p.U l
/-- 化简求push的值 -/
theorem push9 (φ:P →ₐ[K] R) (α:P):push A φ (p.pSEqTeichmuller α) = p.pSEqTeichmuller (φ α) := by
  simp [pSEqTeichmuller, map_sum]
/-- 由fderivEqElim推得algMap258 -/
theorem algMap258 (a:K):(p.pSEqTeichmuller (algebraMap K R a):R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.fderivEqElim, TensorProduct.tmul_sum, pSEqTeichmuller]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]
/-- 核验点与超平面中的a -/
theorem inlEq (a:K):(p.pSEqTeichmuller a:K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.algMap258 a
/-- 化简证pSEqTeichmuller为一 -/
theorem one144:(p.pSEqTeichmuller (0:R):R ⊗[K] A) = 1 := by
  have h:p.e 0 = 1 := by simpa using p.toLinRingHom 0 0
  have := p.algMap258 (R := R) 0
  rwa [map_zero, h] at this
/-- 核对pSEqTeichmuller与积相等 -/
theorem addEqMul47 [Infinite K] (a b:R):(p.pSEqTeichmuller (a+b):R ⊗[K] A) = p.pSEqTeichmuller a*p.pSEqTeichmuller b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := ncardEqMap (K := K) 1 1 a b
  have:(p.pSEqTeichmuller (a'+b'):GeneralPositionA K ⊗[K] A) = p.pSEqTeichmuller a'*p.pSEqTeichmuller b' := haveZero2.ext fun ψ => by
    simp [push9, inlEq, p.toLinRingHom]
  simpa [push9] using congrArg (push A φ) this
/-- 定义mvPE -/
def mvPE [Infinite K] (α:R):(R ⊗[K] A)ˣ :=
  ⟨p.pSEqTeichmuller α, p.pSEqTeichmuller (-α), by rw [← addEqMul47, add_neg_cancel, one144], by rw [← addEqMul47, neg_add_cancel, one144]⟩
variable [Infinite K]
/-- 按定义证明isUnitUnitsEq -/
@[simp] theorem isUnitUnitsEq (α:R):(p.mvPE α).1 = p.pSEqTeichmuller α := rfl
/-- 推出p.mvPE (a+b)=p.mvPE a*p.mvPE b -/
theorem isUnit6 (a b:R):p.mvPE (a+b) = p.mvPE a*p.mvPE b := Units.ext (p.addEqMul47 a b)
/-- 将unitsPush值化为p.mvPE (φ α) -/
theorem unitsPushE (φ:P →ₐ[K] R) (α:P):unitsPush A φ (p.mvPE α) = p.mvPE (φ α) := Units.ext (p.push9 φ α)
/-- 把代数映射化为const -/
theorem algEqConst2 (a:K):p.mvPE (algebraMap K R a) = const R (p.e a) := Units.ext (p.algMap258 a)
/-- 推出p.mvPE a=const K (p.e a) -/
theorem constE9 (a:K):p.mvPE a = const K (p.e a) := p.algEqConst2 a
end RangeGroup
/-- 用积定义inl10 -/
def inl10 {G:Type} [Group G] (u v:R → G) (t:Rˣ):G := u t*v (-(t⁻¹:Rˣ))*u t
/-- 化简得addLeMax2 u v t=inl10 u v t -/
theorem inl2 {F G:Type} [Field F] [Group G] (u v:F → G) (t:Fˣ):addLeMax2 u v t = inl10 u v t := by
  simp [addLeMax2, inl10]
/-- 用外延性得g=h -/
theorem gEqH2 {g h:SpecialLinearGroup (Fin 2) R} (e:(g:Matrix (Fin 2) (Fin 2) R) = h):g = h :=
  Subtype.ext e
/-- 按定义，把specGroup3化为矩阵 -/
theorem mat454 (a:R):(specGroup3 a:Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
/-- 按定义，把specGroup化为矩阵 -/
theorem mat467 (a:R):(specGroup a:Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
/-- 按定义，把specGroup2化为矩阵 -/
theorem mat614 (t:Rˣ):(specGroup2 t:Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹:Rˣ):R), 0; 0, (t:R)] := rfl
/-- 将specGroup3化为积 -/
theorem addEqMul23 (a b:R):specGroup3 (a+b) = specGroup3 a*specGroup3 b := by
  apply gEqH2
  simp [mat454]
/-- 将specGroup化为积 -/
theorem addEqMul18 (a b:R):specGroup (a+b) = specGroup a*specGroup b := by
  apply gEqH2
  simp [mat467, add_comm]
/-- 分类，把映射化为specGroup3 -/
theorem specLinGroup (f:P →+* R) (a:P):SpecialLinearGroup.map f (specGroup3 a) = specGroup3 (f a) := by
  apply gEqH2
  change (!![1, 0; a, 1]:Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- 分类，把映射化为specGroup -/
theorem specLinGroup2 (f:P →+* R) (a:P):SpecialLinearGroup.map f (specGroup a) = specGroup (f a) := by
  apply gEqH2
  change (!![1, a; 0, 1]:Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- 化简证核对inl10与矩阵相等 -/
theorem specLinGroup4 (t:Rˣ):((inl10 specGroup3 specGroup t:SpecialLinearGroup (Fin 2) R):Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹:Rˣ):R); (t:R), 0] := by
  simp [inl10, mat454, mat467]
/-- 由specLinGroup4推得mulEqPow28 -/
theorem mulEqPow28 (t:Rˣ) (a:R) :
    inl10 specGroup3 specGroup t*specGroup3 a = specGroup (-a*(t⁻¹:Rˣ)^2)*inl10 specGroup3 specGroup t := by
  apply gEqH2
  simp [specLinGroup4, mat454, mat467, pow_two, mul_assoc, mul_comm a]
/-- 由pow_two推得mulEqPow31 -/
theorem mulEqPow31 (t:Rˣ) (b:R) :
    inl10 specGroup3 specGroup t*specGroup b = specGroup3 (-(t^2*b))*inl10 specGroup3 specGroup t := by
  apply gEqH2
  have:(t:R)^2*b*(t⁻¹:Rˣ) = t*b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [specLinGroup4, mat454, mat467, this]
/-- 将逆元写作specGroup2值 -/
theorem mul654 (t:Rˣ):inl10 specGroup3 specGroup t*(inl10 specGroup3 specGroup 1)⁻¹ = specGroup2 t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply gEqH2
  simp [specLinGroup4, mat614]
/-- 证明specGroup2保持乘法 -/
theorem mul650 (s t:Rˣ):specGroup2 (s*t) = specGroup2 s*specGroup2 t := by
  apply gEqH2
  simp [mat614, mul_comm]
/-- InlH含ρ及u -/
structure InlH (K A:Type) [Field K] [Ring A] [Algebra K A] where
  ρ:SpecialLinearGroup (Fin 2) K →* Aˣ
  u:RangeGroup K A
  v:RangeGroup K A
  hEq16: ∀ a, u.e a = ρ (specGroup3 a)
  hEq19: ∀ a, v.e a = ρ (specGroup a)
namespace InlH
variable [Infinite K] (r:InlH K A)
/-- 由inl10构造n₀ -/
def n₀ (t:Rˣ):(R ⊗[K] A)ˣ := inl10 r.u.mvPE r.v.mvPE t
/-- 把unitsPush化为r.n₀ -/
theorem unitsEqUnits (φ:P →ₐ[K] R) (t:Pˣ):unitsPush A φ (r.n₀ t) = r.n₀ (Units.map (φ:P →* R) t) := by
  simp [n₀, inl10, RangeGroup.unitsPushE]
/-- 把r.n₀ t化为const -/
theorem const8 (t:Kˣ):r.n₀ t = const K (r.ρ (inl10 specGroup3 specGroup t)) := by
  simp only [n₀, inl10, RangeGroup.constE9, r.hEq16, r.hEq19, map_mul]
/-- 由unitsEqUnits推得mulEqPow24 -/
theorem mulEqPow24 (t:Rˣ) (a:R):r.n₀ t*r.u.mvPE a = r.v.mvPE (-a*(t⁻¹:Rˣ)^2)*r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := ncardEqMap (K := K) 1 t a 0
  have:r.n₀ t'*r.u.mvPE a' = r.v.mvPE (-a'*(t'⁻¹:(GeneralPositionA K)ˣ)^2)*r.n₀ t' := haveZero2.zE32 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulEqPow28 (Units.map (ψ:GeneralPositionA K →* K) t') (ψ a'))
    simpa [unitsEqUnits, RangeGroup.unitsPushE, const8, RangeGroup.constE9, r.hEq16, r.hEq19] using this
  simpa [unitsEqUnits, RangeGroup.unitsPushE] using congrArg (unitsPush A φ) this
/-- 由unitsEqUnits推得mulEqPow29 -/
theorem mulEqPow29 (t:Rˣ) (b:R):r.n₀ t*r.v.mvPE b = r.u.mvPE (-(t^2*b))*r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := ncardEqMap (K := K) 1 t b 0
  have:r.n₀ t'*r.v.mvPE b' = r.u.mvPE (-(t'^2*b'))*r.n₀ t' := haveZero2.zE32 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulEqPow31 (Units.map (ψ:GeneralPositionA K →* K) t') (ψ b'))
    simpa [unitsEqUnits, RangeGroup.unitsPushE, const8, RangeGroup.constE9, r.hEq16, r.hEq19] using this
  simpa [unitsEqUnits, RangeGroup.unitsPushE] using congrArg (unitsPush A φ) this
/-- 用逆元定义h₀ -/
def h₀ (t:Rˣ):(R ⊗[K] A)ˣ := r.n₀ t*(r.n₀ 1)⁻¹
/-- 把unitsPush化为r.h₀ -/
theorem unitsEqUnits2 (φ:P →ₐ[K] R) (t:Pˣ):unitsPush A φ (r.h₀ t) = r.h₀ (Units.map (φ:P →* R) t) := by
  simp [h₀, unitsEqUnits]
/-- 把r.h₀ t化为const -/
theorem const11 (t:Kˣ):r.h₀ t = const K (r.ρ (specGroup2 t)) := by
  simp only [h₀, const8, ← mul654, map_mul, map_inv]
/-- 证明h₀保持乘法 -/
theorem mul677 (s t:Rˣ):r.h₀ (s*t) = r.h₀ s*r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := ncardEqMap (K := K) s t 0 0
  have:r.h₀ (s'*t') = r.h₀ s'*r.h₀ t' := haveZero2.zE32 fun ψ => by
    simp [unitsEqUnits2, const11, mul650]
  simpa [unitsEqUnits2] using congrArg (unitsPush A φ) this
/-- 将(r.h₀ t).1展开为有限和 -/
theorem sum134 (I:Finset ℤ) (w:ℤ → ℤ) (π:ℤ → A)
    (h: ∀ t:Kˣ, (r.ρ (specGroup2 t)).1 = ∑ i ∈ I, (t:K)^w i • π i) (t:Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t^w i:Rˣ):R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := ncardEqMap (K := K) 1 t 0 0
  have hp: ∀ {S:Type} [CommRing S] [Algebra K S] (ψ:GeneralPositionA K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t'^w i:(GeneralPositionA K)ˣ):GeneralPositionA K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ:GeneralPositionA K →* S) t'^w i:Sˣ):S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, pushE3, ← map_zpow]
    rfl
  have:(r.h₀ t').1 = ∑ i ∈ I, ((t'^w i:(GeneralPositionA K)ˣ):GeneralPositionA K) ⊗ₜ π i := haveZero2.ext fun ψ => by
    rw [hp, ← unitsEqPush, unitsEqUnits2, const11, algMap75, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← unitsEqPush, unitsEqUnits2]
/-- 在点与超平面中选取ϱ -/
theorem midEqMap (F:Type) [Field F] [Algebra K F] :
    ∃ ϱ:SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (specGroup3 a) = r.u.mvPE a) ∧
      (∀ b, ϱ (specGroup b) = r.v.mvPE b) ∧ (∀ t, ϱ (specGroup2 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw: ∀ (t:F) (ht:t ≠ 0), addLeMax2 r.u.mvPE r.v.mvPE t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    inl2 r.u.mvPE r.v.mvPE (Units.mk0 t ht)
  have hw₁:addLeMax2 r.u.mvPE r.v.mvPE (1:F) = r.n₀ 1 := inl2 r.u.mvPE r.v.mvPE (1:Fˣ)
  obtain ⟨ϱ, hu, hvAux⟩ := exSpecGroup (F := F) r.u.mvPE r.v.mvPE r.u.isUnit6 r.v.isUnit6
    (fun t ht a => by rw [hw t ht, mulEqPow24]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, mulEqPow29]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.mul677 _ _).symm)
  refine ⟨ϱ, hu, hvAux, fun t => ?_, fun g => ?_⟩
  · simp only [← mul654, h₀, n₀, inl10, map_mul, map_inv, hu, hvAux]
  · have := MonoidHom.eq_of_eqOn_dense (sgCl (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, specLinGroup, hu, RangeGroup.algEqConst2, r.hEq16]
        · simp only [MonoidHom.comp_apply, specLinGroup2, hvAux, RangeGroup.algEqConst2, r.hEq19])
    exact DFunLike.congr_fun this g
end InlH
end APF.ResGeo.ContractNeg
end
end

/- P.M28492 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open Matrix TensorProduct
variable {K:Type} [Field K] {W:Type} [AddCommGroup W] [Module K W]
/-- EndFunc含π及U -/
structure EndFunc (K W:Type) [Field K] [AddCommGroup W] [Module K W] (n:ℕ) where
  π:ℤ → Module.End K W
  U:ℕ → Module.End K W
  V:ℕ → Module.End K W
  ρ:SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  hRange2: ∀ α, (ρ (specGroup3 α)).1 = ∑ l ∈ Finset.range (2*n+1), α^l • U l
  hRangeE: ∀ β, (ρ (specGroup β)).1 = ∑ l ∈ Finset.range (2*n+1), β^l • V l
  hIcoE: ∀ t:Kˣ, (ρ (specGroup2 t)).1 = ∑ i ∈ Finset.Ico (-(n:ℤ)) n, (t:K)^(-2*i-1) • π i
/-- 要求点与超平面中s.elim非零 -/
def ElimDeg (s:OnePoint K) (r:RatFunc K):Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
/-- 取所给向量张成的子模 -/
def smFunc2 (s:OnePoint K) (S:Submodule K W):Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, ElimDeg s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
/-- 要求存在w实现w等式 -/
def OneSm (c:K) (w:RatFunc K ⊗[K] W) (x:W):Prop :=
  ∃ w' ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x+(RatFunc.X-RatFunc.C c) • w'
/-- 用r刻画ElimDeg s r -/
private theorem iffIffOnePt {s:OnePoint K} {r:RatFunc K}:ElimDeg s r ↔ r ∈ ContractNeg.idealAdj s := ContractNeg.elimIff6.symm
/-- 按定义得r ⊗ₜ x∈smFunc2 s S -/
private theorem smSpanMem {s:OnePoint K} {S:Submodule K W} {r:RatFunc K} {x:W} (hr:r ∈ ContractNeg.idealAdj s)
    (hx:x ∈ S):r ⊗ₜ x ∈ smFunc2 s S := Submodule.subset_span ⟨r, x, iffIffOnePt.2 hr, hx, rfl⟩
/-- 归纳证signType2属于idealAdj -/
private theorem ratFuncMem4 {s:OnePoint K} {S:Submodule K W} (f:Module.Dual K W) {w:RatFunc K ⊗[K] W}
    (hw:w ∈ smFunc2 s S):ContractNeg.signType2 (RatFunc K) f w ∈ ContractNeg.idealAdj s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [ContractNeg.signTypeE2]
    exact ContractNeg.ratEqMulMem _ (iffIffOnePt.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact ContractNeg.ratEqMulMem _ ha
/-- 由同余性证线性组合得x=x' -/
theorem OneSm.isomorphicA {c:K} {w:RatFunc K ⊗[K] W} {x x':W} (h:OneSm c w x) (h':OneSm c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (ContractNeg.signType2 (RatFunc K) f) e
  simp only [map_add, map_smul, ContractNeg.signTypeE2, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine ContractNeg.aEqZero11 (c := c) (sub_mem (ratFuncMem4 f hu') (ratFuncMem4 f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
/-- 要求S在两算子下稳定 -/
def EndFunc.DerMid {n:ℕ} (R:EndFunc K W n) (S:Submodule K W):Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
/-- 归纳证数乘属于smFunc2 s S -/
private theorem baseChangeMem2 {s:OnePoint K} {S:Submodule K W} {r:RatFunc K} (hr:r ∈ ContractNeg.idealAdj s)
    {T:Module.End K W} (hT: ∀ x ∈ S, T x ∈ S) {w:RatFunc K ⊗[K] W} (hw:w ∈ smFunc2 s S) :
    r • T.baseChange (RatFunc K) w ∈ smFunc2 s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact smSpanMem (mul_mem hr (iffIffOnePt.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
/-- 改写证和式属于smFunc2 s S -/
private theorem rangeMem14 {s:OnePoint K} {S:Submodule K W} {r:RatFunc K} (hr:r ∈ ContractNeg.idealAdj s) (N:ℕ)
    {T:ℕ → Module.End K W} (hT: ∀ l, ∀ x ∈ S, T l x ∈ S) {w:RatFunc K ⊗[K] W} (hw:w ∈ smFunc2 s S) :
    (∑ l ∈ Finset.range N, r^l • (T l).baseChange (RatFunc K)) w ∈ smFunc2 s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => baseChangeMem2 (pow_mem hr l) (hT l) hw
/-- 构造OneSm所需见证 -/
private theorem OneSm.aevalIff (c:K):OneSm c (0:RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
/-- 改写得OneSm c (w+w') (x+x') -/
private theorem OneSm.add {c:K} {w w':RatFunc K ⊗[K] W} {x x':W} (h:OneSm c w x) (h':OneSm c w' x') :
    OneSm c (w+w') (x+x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u+u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
/-- 改写传递OneSm条件 -/
private theorem OneSm.baseFunc2 {c:K} (r:ContractNeg.idealAdj (c:OnePoint K)) (T:Module.End K W)
    {w:RatFunc K ⊗[K] W} {x:W} (h:OneSm c w x) :
    OneSm c (r.1 • T.baseChange (RatFunc K) w) (ContractNeg.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := ContractNeg.evalEqZero17 r
  refine ⟨r' ⊗ₜ T x+r.1 • T.baseChange (RatFunc K) u,
    (add_mem) (smSpanMem hr' trivial) (baseChangeMem2 r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e':r.1 • ((1:RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (ContractNeg.ev c r • T x)+(RatFunc.X-RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
/-- 对N归纳证求和保持OneSm -/
private theorem OneSm.rootIff {c:K} (r:ContractNeg.idealAdj (c:OnePoint K)) (N:ℕ) (T:ℕ → Module.End K W)
    {w:RatFunc K ⊗[K] W} {x:W} (h:OneSm c w x) :
    OneSm c ((∑ l ∈ Finset.range N, r.1^l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, ContractNeg.ev c r^l • T l) x) := by
  induction N with
  | zero => simpa using OneSm.aevalIff c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.baseFunc2 (r^N) (T N)
    rw [map_pow] at this
    exact ih.add this
/-- 对hg归纳得p g -/
private theorem sgCl2 {A:Type} [CommRing A] [IsLocalRing A]
    {p:SpecialLinearGroup (Fin 2) A → Prop} (hl: ∀ a, p (specGroup3 a)) (hu: ∀ a, p (specGroup a))
    (hm: ∀ g h, p g → p h → p (g*h)) (g:SpecialLinearGroup (Fin 2) A):p g := by
  have h₀:specGroup3 (0:A) = 1 := by simpa using ContractNeg.addEqMul23 (0:A) 0
  have h₀':specGroup (0:A) = 1 := by simpa using ContractNeg.addEqMul18 (0:A) 0
  have hg:g ∈ Subgroup.closure (Set.range (specGroup3 (A := A)) ∪ Set.range specGroup) := by
    rw [sgCl]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := specGroup3 (-a)) (by rw [← ContractNeg.addEqMul23, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := specGroup (-a)) (by rw [← ContractNeg.addEqMul18, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
/-- 选取g实现映射等式 -/
private theorem exliftA {s:OnePoint K} (g:SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg: ∀ i j, ElimDeg s (g i j)) :
    ∃ g':SpecialLinearGroup (Fin 2) (ContractNeg.idealAdj s), SpecialLinearGroup.map (ContractNeg.idealAdj s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, iffIffOnePt.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (ContractNeg.idealAdj s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
/-- 由ρ和u构造rep -/
private def EndFunc.rep {n:ℕ} (R:EndFunc K W n):ContractNeg.InlH K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2*n+1, R.U, fun a => R.ρ (specGroup3 a), fun a b => by rw [ContractNeg.addEqMul23, map_mul], R.hRange2⟩
  v := ⟨2*n+1, R.V, fun a => R.ρ (specGroup a), fun a b => by rw [ContractNeg.addEqMul18, map_mul], R.hRangeE⟩
  hEq16 _ := rfl
  hEq19 _ := rfl
/-- 在点与超平面中选取ϱ -/
private theorem EndFunc.specEqIco [Infinite K] {n:ℕ} (R:EndFunc K W n) (F:Type) [Field F] [Algebra K F] :
    ∃ ϱ:SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g:SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (specGroup3 α)).1 = ∑ l ∈ Finset.range (2*n+1), α^l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (specGroup β)).1 = ∑ l ∈ Finset.range (2*n+1), β^l • (R.V l).baseChange F) ∧
      ∀ t:Fˣ, (ϱ (specGroup2 t)).1 = ∑ i ∈ Finset.Ico (-(n:ℤ)) n, (t:F)^(-2*i-1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, hvAux, hd, hc⟩ := R.rep.midEqMap F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ: ∀ (r:F) (T:Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have hLamBd3: ∀ g, (((Units.map (Θ:_ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ:_ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [hLamBd3, hc, ContractNeg.algMap75, hΘ, one_smul]; rfl
  · rw [hLamBd3, hu, ContractNeg.RangeGroup.isUnitUnitsEq, ContractNeg.RangeGroup.pSEqTeichmuller, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hLamBd3, hvAux, ContractNeg.RangeGroup.isUnitUnitsEq, ContractNeg.RangeGroup.pSEqTeichmuller, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hLamBd3, hd, R.rep.sum134 _ (fun i => -2*i-1) R.π R.hIcoE, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
/-- 选取ϱ满足OneSm -/
theorem EndFunc.midEqMap [Infinite K] {n:ℕ} (R:EndFunc K W n) :
    ∃ ϱ:SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g:SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (specGroup β)).1 = ∑ l ∈ Finset.range (2*n+1), β^l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t:(RatFunc K)ˣ, (ϱ (specGroup2 t)).1 =
        ∑ i ∈ Finset.Ico (-(n:ℤ)) n, (t:RatFunc K)^(-2*i-1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g:SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, ElimDeg s (g i j)) → ∀ S, R.DerMid S →
        ∀ w ∈ smFunc2 s S, (ϱ g).1 w ∈ smFunc2 s S) ∧
      ∀ (c:K) (g:SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀:SpecialLinearGroup (Fin 2) K),
        (∀ i j, ElimDeg (c:OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, OneSm c w x → OneSm c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, hvAux, hd⟩ := R.specEqIco (RatFunc K)
  refine ⟨ϱ, hc, hvAux, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := exliftA g hg
    clear hg
    induction g using sgCl2 with
    | hl a =>
      intro w hw
      rw [ContractNeg.specLinGroup, hu]
      exact rangeMem14 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [ContractNeg.specLinGroup2, hvAux]
      exact rangeMem14 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := exliftA g fun i j => (hg i j).1
    obtain rfl:g₀ = SpecialLinearGroup.map (ContractNeg.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using sgCl2 with
    | hl a =>
      intro w x hw
      rw [ContractNeg.specLinGroup, ContractNeg.specLinGroup, hu, R.hRange2]
      exact hw.rootIff a _ _
    | hu a =>
      intro w x hw
      rw [ContractNeg.specLinGroup2, ContractNeg.specLinGroup2, hvAux, R.hRangeE]
      exact hw.rootIff a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end APF.ResGeo
end
end

/- P.M27062 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.RatOnePt
variable {K:Type} [Field K]
/-- 用代数映射定义mNePoly -/
abbrev mNePoly:K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
/-- 取值为RatFunc.X-RatFunc.C c -/
abbrev aevalId (c:K):RatFunc K := RatFunc.X-RatFunc.C c
/-- 化简得mNePoly (X-C c)=aevalId c -/
theorem subEqEvalE (c:K):mNePoly (X-C c) = aevalId c := by simp
/-- 点与超平面中mNePoly p非零 -/
theorem iffNotIffNotNotNot {p:K[X]} (h:p ≠ 0):mNePoly p ≠ 0 := RatFunc.algebraMap_ne_zero h
/-- 点与超平面中aevalId c非零 -/
theorem evalNeZero (c:K):aevalId c ≠ 0 := subEqEvalE c ▸ iffNotIffNotNotNot (X_sub_C_ne_zero c)
/-- 推出mNePoly r.denom*r=mNePoly r.num -/
theorem denomEqNum (r:RatFunc K):mNePoly r.denom*r = mNePoly r.num := by
  have h := iffNotIffNotNotNot r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]
/-- 验证点与超平面的ElimDeg -/
theorem onePt27 {c:K} (p:K[X]) {q:K[X]} (hq:q.eval c ≠ 0):ElimDeg (c:OnePoint K) (mNePoly p/mNePoly q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)
/-- 用r.intDegree≤0刻画ElimDeg -/
theorem oneIffDeg {r:RatFunc K}:ElimDeg OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl
/-- 对s归纳得ElimDeg s (r*r') -/
theorem oneRec {s:OnePoint K} {r r':RatFunc K} (h:ElimDeg s r) (h':ElimDeg s r'):ElimDeg s (r*r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [oneIffDeg] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this
/-- 对s归纳得ElimDeg s (r+r') -/
theorem oneRec2 {s:OnePoint K} {r r':RatFunc K} (h:ElimDeg s r) (h':ElimDeg s r'):ElimDeg s (r+r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [oneIffDeg] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r+r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this
/-- 对s归纳得ElimDeg s (RatFunc.C a) -/
theorem ratFunc65 (s:OnePoint K) (a:K):ElimDeg s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [oneIffDeg]
  | coe c => simp [ElimDeg]
/-- 用条件集定义psIdl -/
def psIdl (s:OnePoint K):Subalgebra K (RatFunc K) := {
  carrier := {r | ElimDeg s r}
  mul_mem' := oneRec, add_mem' := oneRec2
  algebraMap_mem' := ratFunc65 s }
/-- 按定义得r∈psIdl s↔ElimDeg s r -/
theorem genMem2 {s:OnePoint K} {r:RatFunc K}:r ∈ psIdl s ↔ ElimDeg s r := Iff.rfl
/-- 化简证mNePoly p属于psIdl -/
theorem onePtMem (c:K) (p:K[X]):mNePoly p ∈ psIdl (c:OnePoint K) := by simp [genMem2, ElimDeg]
/-- aevalId c'属于psIdl -/
theorem evalOnePt3 (c c':K):aevalId c' ∈ psIdl (c:OnePoint K) := subEqEvalE c' ▸ onePtMem c _
/-- 商属于psIdl -/
theorem presheafRing {c:K} (p:K[X]) {q:K[X]} (hq:q.eval c ≠ 0):mNePoly p/mNePoly q ∈ psIdl (c:OnePoint K) :=
  onePt27 p hq
/-- 化简证逆元属于psIdl -/
theorem detNe {c:K} {q:K[X]} (hq:q.eval c ≠ 0):(mNePoly q)⁻¹ ∈ psIdl (c:OnePoint K) := by
  simpa using presheafRing 1 hq
/-- 改写证aevalId c^a属于psIdl -/
theorem evalOnePt (c:K) {a:ℤ} (ha:0 ≤ a):aevalId c^a ∈ psIdl (c:OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (evalOnePt3 c c) a
/-- 分情形，把intDegree化为a -/
theorem ratEqA (a:ℤ):(RatFunc.X^a:RatFunc K).intDegree = a := by
  have h (n:ℕ):(RatFunc.X^n:RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl
/-- 整数运算证属于psIdl的判据 -/
theorem ratIffDeg (a:ℤ) {p q:K[X]} (hp:p ≠ 0) (hq:q ≠ 0) :
    RatFunc.X^a*(mNePoly p/mNePoly q) ∈ psIdl (OnePoint.infty:OnePoint K) ↔ a+p.natDegree ≤ q.natDegree := by
  rw [genMem2, oneIffDeg, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (iffNotIffNotNotNot hp) (iffNotIffNotNotNot hq)), RatFunc.intDegree_div (iffNotIffNotNotNot hp) (iffNotIffNotNotNot hq),
    ratEqA, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
/-- 分情形证积属于psIdl -/
theorem ratOnePt (a:ℤ) {p q:K[X]} (hq:q ≠ 0) (h:a+p.natDegree ≤ q.natDegree) :
    RatFunc.X^a*(mNePoly p/mNePoly q) ∈ psIdl (OnePoint.infty:OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (ratIffDeg a hp hq).2 h
/-- 改写证RatFunc.X^a属于psIdl -/
theorem ratOnePt2 {a:ℤ} (ha:a ≤ 0):RatFunc.X^a ∈ psIdl (OnePoint.infty:OnePoint K) := by
  rwa [genMem2, oneIffDeg, ratEqA]
/-- 改写证环化简得(X-C c)^j∣p -/
theorem powDvdP2 {c:K} {p:K[X]} {j:ℕ} {r:RatFunc K} (hr:r ∈ psIdl (c:OnePoint K))
    (h:mNePoly p = aevalId c^j*r):(X-C c)^j ∣ p := by
  have hc:IsCoprime ((X-C c)^j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, subEqEvalE, h, ← denomEqNum r]
  ring
/-- 化简得a j=0 -/
theorem valEqZero274 {c:K} {e:ℕ} (a:Fin e → K) (j:Fin e)
    (h:(X-C c)^((j:ℕ)+1) ∣ ∑ i:Fin e, a i • (X-C c)^(i:ℕ)):a j = 0 := by
  have h' := map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
section CoprimeCardCondition
variable {k:ℕ} (b:Fin k → K) (n:Fin k → ℕ)
/-- 用连乘定义monicMonic -/
def monicMonic:K[X] := ∏ v, (X-C (b v))^n v
/-- 推出(monicMonic b n).Monic -/
theorem monic19:(monicMonic b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
/-- 点与超平面中monicMonic非零 -/
theorem valNeZero62:monicMonic b n ≠ 0 := (monic19 b n).ne_zero
/-- 将次数展开为求和 -/
theorem natEqSum:(monicMonic b n).natDegree = ∑ v, n v := by
  rw [monicMonic, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
/-- 化简证求值非零 -/
theorem evalNeZero13 {s:K} (hs: ∀ v, s ≠ b v):(monicMonic b n).eval s ≠ 0 := by
  rw [monicMonic, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
/-- 化简证使monicMonic与积相等 -/
theorem evalNePow (hb:Function.Injective b) (v:Fin k) :
    ∃ q:K[X], q.eval (b v) ≠ 0 ∧ monicMonic b n = (X-C (b v))^n v*q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X-C (b w))^n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end CoprimeCardCondition
end APF.ResGeo.RatOnePt
end
end

/- P.M56888 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.GenJac2
variable {K V W:Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
section Extend
variable (inc:W →ₗ[K] V) (pr:V →ₗ[K] W)
/-- 用和定义linInc -/
def linInc (f:W →ₗ[K] W):V →ₗ[K] V := LinearMap.id+inc ∘ₗ (f-LinearMap.id) ∘ₗ pr
/-- 按定义，将linInc化为和 -/
theorem inc2 (f:W →ₗ[K] W) (v:V):linInc inc pr f v = v+inc (f (pr v)-pr v) := rfl
variable {inc pr}
/-- 推出pr (linInc inc pr f v)=f (pr v) -/
theorem incE3 (h: ∀ w, pr (inc w) = w) (f:W →ₗ[K] W) (v:V) :
    pr (linInc inc pr f v) = f (pr v) := by
  rw [inc2, map_add, h]
  abel
/-- 改写核对linInc的等式 -/
theorem inc4 (h: ∀ w, pr (inc w) = w) (f g:W →ₗ[K] W) (v:V) :
    linInc inc pr f (linInc inc pr g v) = linInc inc pr (f ∘ₗ g) v := by
  rw [inc2 inc pr f, incE3 h, inc2, inc2, LinearMap.comp_apply,
    map_sub, map_sub, map_sub]
  abel
/-- 选取ρ实现ρ g v等式 -/
theorem incE (h: ∀ w, pr (inc w) = w) :
    ∃ ρ:(W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v+inc (g (pr v)-pr v) := by
  have hinv: ∀ g:W ≃ₗ[K] W, ∀ v,
      linInc inc pr g.toLinearMap (linInc inc pr g.symm.toLinearMap v) = v := fun g v => by
    rw [inc4 h, inc2]
    simp
  let E:(W ≃ₗ[K] W) → (V ≃ₗ[K] V) := fun g =>
    LinearEquiv.ofLinearMap (linInc inc pr g.toLinearMap) (linInc inc pr g.symm.toLinearMap)
      (LinearMap.ext (hinv g)) (LinearMap.ext (hinv g.symm))
  refine ⟨MonoidHom.mk' E fun f g => LinearEquiv.ext fun v => ?_, fun g v => rfl⟩
  exact (inc4 h f.toLinearMap g.toLinearMap v).symm
end Extend
section Frames
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- 化简证使g (v i)与w i相等 -/
theorem xE55 (v w:ι → V) (φ ψ:ι → Module.Dual K V)
    (incA: ∀ i j, φ i (v j) = if i = j then 1 else 0) (inc3: ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw: ∀ i j, φ i (w j) = 0) (incA2: ∀ i j, ψ i (v j) = 0) :
    ∃ g:V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f:V →ₗ[K] V := LinearMap.id - ∑ i, (φ i-ψ i).smulRight (v i-w i)
  have hf: ∀ x, f x = x - ∑ i, (φ i x-ψ i x) • (v i-w i) := fun x => by
    simp [f, LinearMap.sum_apply]
  have hφ: ∀ i x, φ i (f x) = ψ i x := fun i x => by
    simp [hf, incA, hφw]
  have hψ: ∀ i x, ψ i (f x) = φ i x := fun i x => by
    simp [hf, incA2, inc3]
  have hinv:Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp only [hφ, hψ]
    rw [hf x, sub_sub, ← Finset.sum_add_distrib]
    simp [← add_smul]
  refine ⟨LinearEquiv.ofInvolutive f hinv, fun i => ?_, fun i x => hφ i x, fun x h₁ h₂ => ?_⟩
  · change f (v i) = w i
    simp [hf, incA, incA2]
  · change f x = x
    simp [hf, h₁, h₂]
omit [Fintype ι] in
/-- 选取φ实现φ i (v j)等式 -/
theorem mvPNeEval3 (v:ι → V) (hvAux:LinearIndependent K v) :
    ∃ φ:ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hvAux)
  refine ⟨fun i => Finsupp.lapply i ∘ₗ L, fun i j => ?_⟩
  have := LinearMap.congr_fun hL (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at this
  simp [this, Finsupp.single_apply, eq_comm]
/-- 选取v实现φ i (v j)等式 -/
theorem exHsurjMap (φ:ι → Module.Dual K V) (hφ:LinearIndependent K φ) :
    ∃ v:ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hsurj:LinearMap.range (LinearMap.pi φ) = ⊤ := by
    by_contra hNeA
    obtain ⟨f, rEqZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeA)
    have hsum: ∑ i, f (Pi.single i 1) • φ i = 0 := by
      ext x
      have hx:f (LinearMap.pi φ x) = 0 := hf ⟨x, rfl⟩
      rw [← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at hx
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul]
      simp
    refine rEqZero (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hsum i
  choose v hvAux using fun j => LinearMap.range_eq_top.1 hsurj (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congrFun (hvAux j) i⟩
end Frames
end APF.ResGeo.GenJac2
end
end

/- P.M55535 -/
section
open scoped OnePoint
open Matrix
noncomputable section
namespace APF.ResGeo.GenJac2
variable {K:Type*} [Field K]
/-- 逐分支定义rep -/
def rep:OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s:K) => ![s, 1]
/-- 按定义，把rep化为向量 -/
@[simp] theorem rep13:rep (∞ : OnePoint K) = ![1, 0] := rfl
/-- 按定义，把rep化为向量 -/
@[simp] theorem rep4 (s:K):rep (s:OnePoint K) = ![s, 1] := rfl
/-- 取dim4为x 0*y 1-x 1*y 0 -/
def dim4 (x y:Fin 2 → K):K := x 0*y 1-x 1*y 0
/-- 对s归纳证dim4为零的判据 -/
theorem dimIff {s t:OnePoint K}:dim4 (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [dim4, sub_eq_zero]
/-- 环化简得dim4 (r•x) y=r*dim4 x y -/
theorem dim9 (r:K) (x y:Fin 2 → K):dim4 (r • x) y = r*dim4 x y := by
  simp only [dim4, Pi.smul_apply, smul_eq_mul]
  ring
/-- 将dim4值化为M.det*dim4 x y -/
theorem dimEqDet (M:Matrix (Fin 2) (Fin 2) K) (x y:Fin 2 → K) :
    dim4 (M *ᵥ x) (M *ᵥ y) = M.det*dim4 x y := by
  simp only [dim4, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring
variable [DecidableEq K]
/-- 对c归纳证使积与数乘相等 -/
theorem rNeRep (γ:GL (Fin 2) K) (c:OnePoint K) :
    ∃ r:K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep: ∀ c:OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩
/-- 化简得γ•c=d -/
theorem dId7 {γ:GL (Fin 2) K} {c d:OnePoint K} {r:K}
    (h:γ.val *ᵥ rep c = r • rep d):γ • c = d := by
  obtain ⟨r', hr', h'⟩ := rNeRep γ c
  have hw:dim4 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, dim9]
    simp [dim4, mul_comm]
  rw [dim9] at hw
  exact dimIff.1 ((mul_eq_zero.1 hw).resolve_left hr')
/-- 选取γ满足γ -/
theorem onePt44 {s t u:OnePoint K} (h₁:s ≠ t) (h₂:s ≠ u) (h₃:t ≠ u) :
    ∃ γ:GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0:K):OnePoint K) = t ∧
      γ • ((1:K):OnePoint K) = u := by
  have hst:dim4 (rep s) (rep t) ≠ 0 := fun h => h₁ (dimIff.1 h)
  have ha:dim4 (rep u) (rep t) ≠ 0 := fun h => h₃ (dimIff.1 h).symm
  have hb:dim4 (rep s) (rep u) ≠ 0 := fun h => h₂ (dimIff.1 h)
  set a := dim4 (rep u) (rep t) with ha'
  set b := dim4 (rep s) (rep u) with hb'
  let M:Matrix (Fin 2) (Fin 2) K := !![a*rep s 0, b*rep t 0; a*rep s 1, b*rep t 1]
  have hdetAux:M.det ≠ 0 := by
    have:M.det = a*b*dim4 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, dim4]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hdetAux, dId7 (r := a) ?_,
    dId7 (r := b) ?_, dId7 (r := dim4 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', dim4] <;> ring
/-- 选取γ满足γ -/
theorem addEqCoprime {s t u s' t' u':OnePoint K} (h₁:s ≠ t) (h₂:s ≠ u) (h₃:t ≠ u)
    (h₁':s' ≠ t') (h₂':s' ≠ u') (h₃':t' ≠ u') :
    ∃ γ:GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := onePt44 h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := onePt44 h₁' h₂' h₃'
  exact ⟨γ'*γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩
end APF.ResGeo.GenJac2
end
end

/- P.M01774 -/
section
namespace APF.RpowLtLtLogb
variable {q t μ:ℝ}
/-- 线性组合证积的上下界 -/
theorem zModIff (hq:1 < q) (ht:0 < t) (hμ:0 < μ) :
    t ≤ μ*q ^ ⌈Real.logb q (t/μ)⌉ ∧ μ*q ^ ⌈Real.logb q (t/μ)⌉ < q*t := by
  have e:q^Real.logb q (t/μ) = t/μ := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb q (t/μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb q (t/μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  constructor <;> linarith
/-- 线性组合得q*(μ*q^m)≤μ*q^n -/
theorem powBd462 (hq:1 < q) (hμ:0 < μ) {m n:ℤ} (h:m < n):q*(μ*q^m) ≤ μ*q^n := by
  have h₁:q^(m+1) ≤ q^n := zpow_le_zpow_right₀ hq.le h
  rw [zpow_add_one₀ (by linarith)] at h₁
  nlinarith
/-- 反证得m=n -/
theorem isomorphicA (hq:1 < q) (hμ:0 < μ) {m n:ℤ} (hm:t ≤ μ*q^m ∧ μ*q^m < q*t)
    (hn:t ≤ μ*q^n ∧ μ*q^n < q*t):m = n := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · nlinarith [powBd462 hq hμ h, hm.1, hn.2]
  · nlinarith [powBd462 hq hμ h, hn.1, hm.2]
end APF.RpowLtLtLogb
end

/- P.M66885 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace APF.AeEqIcc
variable {n:Measure ℝ} [IsFiniteMeasure n]
/-- 证明几乎处处非负 -/
theorem valNonneg236 {g:ℝ → ℝ} (hg:Integrable g n) (h: ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have hIccEqIco: ∀ s t, s ≤ t → 0 ≤ ∫ x in Icc s t, g x ∂n := by
    intro s t hst
    obtain ⟨u, hu, hus, hlim⟩ := exists_seq_strictMono_tendsto s
    have hanti:Antitone fun k => Ioc (u k) t := fun i j hij => Ioc_subset_Ioc_left (hu.monotone hij)
    have hI: ⋂ k, Ioc (u k) t = Icc s t := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx => ⟨le_of_tendsto' hlim fun k => (hx k).1.le, (hx 0).2⟩, fun hx k => ⟨(hus k).trans_le hx.1, hx.2⟩⟩
    have := tendsto_setIntegral_of_antitone (fun k => measurableSet_Ioc) hanti ⟨0, hg.integrableOn⟩
    rw [hI] at this
    exact ge_of_tendsto' this fun k => h _ _ ((hus k).le.trans hst)
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr:0 < r)
  rw [Function.comp_apply, setAverage_eq, Real.closedBall_eq_Icc]
  exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (hIccEqIco _ _ (by linarith))
/-- 构造常值示性函数的Lp类 -/
def adjTop (n:Measure ℝ) [IsFiniteMeasure n] {S:Set ℝ} (hS:MeasurableSet S):Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1
/-- 将内积化成积分 -/
theorem intId34 {S:Set ℝ} (hS:MeasurableSet S) (g:Lp ℝ 2 n): ⟪adjTop n hS, g⟫_ℝ = ∫ x in S, g x ∂n := by
  rw [adjTop, L2.inner_indicatorConstLp_one]
/-- 反证得f∈C -/
theorem properCarrier {C:Set (Lp ℝ 2 n)} (hc:IsClosed C) (haddAux: ∀ f ∈ C, ∀ g ∈ C, f+g ∈ C)
    (hsmulA: ∀ (c:ℝ≥0), ∀ f ∈ C, (c:ℝ) • f ∈ C)
    (hI: ∀ s t, s ≤ t → adjTop n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f:Lp ℝ 2 n} (hf:0 ≤ᵐ[n] f) :
    f ∈ C := by
  let C':ProperCone ℝ (Lp ℝ 2 n) :=
    { carrier := C, add_mem' := fun {f g} hf hg => haddAux f hf g hg
      zero_mem' := by simpa using hsmulA 0 _ (hI 0 0 le_rfl)
      smul_mem' := fun c f hf => hsmulA ⟨c.1, c.2⟩ f hf
      isClosed' := hc }
  by_contra hn
  obtain ⟨g, hg, hgf⟩ := C'.hyperplane_separation' (x₀ := f) hn
  have hg0:0 ≤ᵐ[n] g := valNonneg236 ((Lp.memLp g).integrable one_le_two) fun s t hst => by
    rw [← intId34 measurableSet_Ioc]; exact hg _ (hI s t hst)
  refine hgf.not_ge ?_
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, hg0] with x h₁ h₂
  simpa using mul_nonneg h₂ h₁
/-- 要求MemLp φ 2 n∧0≤ᵐ[n] φ -/
def IntLog (n:Measure ℝ) (φ:ℝ → ℝ):Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ
namespace IntLog
variable {φ ψ:ℝ → ℝ}
omit [IsFiniteMeasure n] in
/-- IntLog对积的封闭性 -/
theorem smul (h:IntLog n φ) (c:ℝ≥0):IntLog n fun x => c*φ x :=
  ⟨h.1.const_mul c, by filter_upwards [h.2] with x h₁ using mul_nonneg c.2 h₁⟩
omit [IsFiniteMeasure n] in
/-- IntLog对差的封闭性 -/
theorem midFldGt (h:IntLog n φ) (h':IntLog n ψ) (hle:ψ ≤ᵐ[n] φ):IntLog n fun x => φ x-ψ x :=
  ⟨h.1.sub h'.1, by filter_upwards [hle] with x h₁ using sub_nonneg.2 h₁⟩
omit [IsFiniteMeasure n] in
/-- 推出IntLog n (S.indicator φ) -/
theorem indicatorA (h:IntLog n φ) {S:Set ℝ} (hS:MeasurableSet S):IntLog n (S.indicator φ) :=
  ⟨h.1.indicator hS.nullMeasurableSet, by filter_upwards [h.2] with x h₁ using Set.indicator_apply_nonneg fun _ => h₁⟩
omit [IsFiniteMeasure n] in
/-- 证明φ x*ψ x可积 -/
theorem intgGtReal (h:IntLog n φ) (h':IntLog n ψ):Integrable (fun x => φ x*ψ x) n := h.1.integrable_mul h'.1
/-- 点与超平面中φ n可积 -/
theorem intgA (h:IntLog n φ):Integrable φ n := h.1.integrable one_le_two
/-- 由单调性得IntLog n φ -/
theorem memBd (hm:Measurable φ) (C:ℝ) (h: ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C):IntLog n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C (by
    filter_upwards [h] with x hx using by rw [Real.norm_of_nonneg hx.1]; exact hx.2), h.mono fun _ hx => hx.1⟩
/-- 构造IntLog所需见证 -/
theorem const {c:ℝ} (hc:0 ≤ c):IntLog n fun _ => c :=
  memBd measurable_const c (.of_forall fun _ => ⟨hc, le_rfl⟩)
end IntLog
/-- 对k归纳得F ψ≤ε*∫ x,ψ x∂n -/
theorem intBd13 {lo hi δ ε:ℝ} (hlo:lo ≤ hi) (hδ:0 < δ) (hs: ∀ᵐ x ∂n, x ∈ Icc lo hi) (F:(ℝ → ℝ) → ℝ)
    (haddAux: ∀ φ ψ χ, IntLog n φ → IntLog n ψ → IntLog n χ → (∀ x, χ x = φ x+ψ x) → F χ ≤ F φ+F ψ)
    (hloc: ∀ t ∈ Icc lo hi, ∀ ψ, IntLog n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t-δ) t) → F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ:ℝ → ℝ} (hψ:IntLog n ψ):F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key: ∀ k:ℕ, ∀ ψ, IntLog n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo+k*δ) → F ψ ≤ ε * ∫ x, ψ x ∂n := by
    intro k
    induction k with
    | zero =>
      intro ψ hψ h
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [h, hs] with x h₁ h₂ hx
      exact ⟨by linarith [h₂.1], by simpa using h₁ hx⟩
    | succ k ih =>
      intro ψ hψ h
      have hS:MeasurableSet (Iic (lo+k*δ)) := measurableSet_Iic
      have h₁ := ih _ (hψ.indicatorA hS) (.of_forall fun x hx => mem_Iic.1 (Set.mem_of_indicator_ne_zero hx))
      have hk:0 ≤ ((k+1:ℕ):ℝ)*δ := by positivity
      have h₂ := hloc (min (lo+(k+1:ℕ)*δ) hi) ⟨le_min (by linarith) hlo, min_le_right _ _⟩ _
        (hψ.indicatorA hS.compl) (by
          filter_upwards [h, hs] with x hx hx' h0
          have hm:lo+k*δ < x := by simpa using Set.mem_of_indicator_ne_zero h0
          have h0Aux:ψ x ≠ 0 := fun e => h0 (Set.indicator_apply_eq_zero.2 fun _ => e)
          refine ⟨?_, le_min (hx h0Aux) hx'.2⟩
          have := min_le_left (lo+(k+1:ℕ)*δ) hi
          push_cast at this ⊢
          linarith)
      have h₃ := haddAux _ _ ψ (hψ.indicatorA hS) (hψ.indicatorA hS.compl) hψ
        fun x => (Set.indicator_self_add_compl_apply _ _ _).symm
      rw [integral_indicator hS] at h₁
      rw [integral_indicator hS.compl] at h₂
      rw [← integral_add_compl hS hψ.intgA]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((hi-lo)/δ)
  refine key k ψ hψ ?_
  filter_upwards [hs] with x hx _
  have := (div_le_iff₀ hδ).1 hk
  linarith [hx.2]
/-- 改写得F ψ≤0 -/
theorem valNonpos8 {lo hi δ₀ C:ℝ} (hlo:lo ≤ hi) (hδ:0 < δ₀) (hs: ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F:(ℝ → ℝ) → ℝ)
    (haddAux: ∀ φ ψ χ, IntLog n φ → IntLog n ψ → IntLog n χ → (∀ x, χ x = φ x+ψ x) → F χ ≤ F φ+F ψ)
    (hloc: ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, IntLog n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t-δ) t) →
      F ψ ≤ C*δ * ∫ x, ψ x ∂n) {ψ:ℝ → ℝ} (hψ:IntLog n ψ):F ψ ≤ 0 := by
  have hc:Continuous fun δ:ℝ => C*δ * ∫ x, ψ x ∂n := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [mul_zero, zero_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with δ hδ using intBd13 hlo hδ.1 hs F haddAux (hloc δ hδ) hψ
end APF.AeEqIcc
end
end

/- P.M41642 -/
section
open Polynomial TensorProduct
noncomputable section
namespace APF.ResGeo.RatOnePt
variable {K:Type} [Field K] {W:Type} [AddCommGroup W] [Module K W]
/-- 按定义得r ⊗ₜ x∈smFunc2 s S -/
theorem smSpanMem {s:OnePoint K} {S:Submodule K W} {r:RatFunc K} {x:W} (hr:r ∈ psIdl s) (hx:x ∈ S) :
    r ⊗ₜ x ∈ smFunc2 s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩
/-- 按定义得f w∈N -/
theorem nMem13 {V:Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f:RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N:Submodule K V) {s:OnePoint K}
    {S:Submodule K W} (h: ∀ r ∈ psIdl s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw:w ∈ smFunc2 s S):f w ∈ N := by
  have:smFunc2 s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw
/-- 推出r•w∈smFunc2 s S -/
theorem nMapMem {s:OnePoint K} {S:Submodule K W} {r:RatFunc K} (hr:r ∈ psIdl s) {w}
    (hw:w ∈ smFunc2 s S):r • w ∈ smFunc2 s S :=
  nMem13 (r • LinearMap.id) _ (fun _ hr' _ hx => smSpanMem (mul_mem hr hr') hx) hw
/-- f.baseChange属于smFunc2 -/
theorem baseChangeMem {s:OnePoint K} {S S':Submodule K W} (f:Module.End K W) (hf: ∀ x ∈ S, f x ∈ S')
    {w} (hw:w ∈ smFunc2 s S):f.baseChange (RatFunc K) w ∈ smFunc2 s S' :=
  nMem13 _ _ (fun _ hr x hx => smSpanMem hr (hf x hx)) hw
/-- 构造有理函数co -/
def co (φ:Module.Dual K W):RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
/-- 化简得co φ (r ⊗ₜ x)=φ x•r -/
theorem ratEqMulEq (φ:Module.Dual K W) (r:RatFunc K) (x:W):co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
/-- 推出co φ w∈psIdl s -/
theorem coneLam {s:OnePoint K} {S:Submodule K W} (φ:Module.Dual K W) {w} (hw:w ∈ smFunc2 s S) :
    co φ w ∈ psIdl s :=
  nMem13 (co φ) (Subalgebra.toSubmodule (psIdl s))
    (fun r hr x _ => ratEqMulEq φ r x ▸ Submodule.smul_mem _ _ hr) hw
/-- 把纯张量的像写成数乘 -/
theorem monomialE {J:Type} [Fintype J] (φ:Module.Dual K W) (f:J → K[X]) (x:J → W) :
    co φ (∑ j, mNePoly (f j) ⊗ₜ x j) = mNePoly (∑ j, φ (x j) • f j) := by
  simp only [map_sum, ratEqMulEq, Algebra.smul_def, map_mul]
  rfl
section Val
variable {c:K} {w w':RatFunc K ⊗[K] W} {x x':W}
/-- 构造OneSm所需见证 -/
theorem ratFunc60 (c:K):OneSm c (0:RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
/-- 改写得OneSm c (w+w') (x+x') -/
theorem huAddMem (h:OneSm c w x) (h':OneSm c w' x'):OneSm c (w+w') (x+x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u+u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
/-- 对s归纳证求和保持OneSm -/
theorem sumMem15 {J:Type} (s:Finset J) {w:J → RatFunc K ⊗[K] W} {x:J → W}
    (h: ∀ j ∈ s, OneSm c (w j) (x j)):OneSm c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ratFunc60 c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact huAddMem (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 按定义证w属于smFunc2 -/
theorem wOnePt (h:OneSm c w x):w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (smSpanMem (one_mem _) trivial) (nMapMem (evalOnePt3 c c) hu)
/-- 改写证环化简传递OneSm条件 -/
theorem evalA8 (p:K[X]) (h:OneSm c w x):OneSm c (mNePoly p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp:mNePoly p = RatFunc.C (p.eval c)+aevalId c*mNePoly q := by
    rw [← subEqEvalE, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := wOnePt h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u+mNePoly q • w, add_mem (Submodule.smul_mem _ _ hu) (nMapMem (onePtMem c q) hw), ?_⟩
  have hC:RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (aevalId c) (p.eval c), ← smul_add, ← e]
/-- 构造OneSm所需见证 -/
theorem evalA12 (c:K) (p:K[X]) (x:W):OneSm c (mNePoly p ⊗ₜ[K] x) (p.eval c • x) := by
  have := evalA8 p (⟨0, zero_mem _, by simp⟩:OneSm c ((1:RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
/-- 化简得OneSm c (aevalId c•w) 0 -/
theorem eval142 (hw:w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K W)):OneSm c (aevalId c • w) 0 :=
  ⟨w, hw, by simp⟩
/-- 改写传递OneSm条件 -/
theorem baseFunc (f:Module.End K W) (h:OneSm c w x):OneSm c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, baseChangeMem (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val
/-- 取所给向量张成的子模 -/
def smFunc (c:K) (z:ℤ → Submodule K W):Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a:ℤ), ∃ r ∈ psIdl (c:OnePoint K), ∃ x ∈ z a, w = aevalId c^(-a) • r ⊗ₜ x}
section smFunc
variable {c:K} {z z':ℤ → Submodule K W}
/-- 按定义证数乘属于smFunc c z -/
theorem evalMem3 (a:ℤ) {r:RatFunc K} (hr:r ∈ psIdl (c:OnePoint K)) {x:W} (hx:x ∈ z a) :
    aevalId c^(-a) • r ⊗ₜ x ∈ smFunc c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
/-- 推出aevalId c^(-a)•u∈smFunc c z -/
theorem evalMem6 (a:ℤ) {u} (hu:u ∈ smFunc2 (c:OnePoint K) (z a)):aevalId c^(-a) • u ∈ smFunc c z :=
  nMem13 (aevalId c^(-a) • LinearMap.id) _ (fun _ hr _ hx => evalMem3 a hr hx) hu
/-- 化简得f w∈N -/
theorem nMem5 {V:Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f:RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N:Submodule K V)
    (h: ∀ a, ∀ r ∈ psIdl (c:OnePoint K), ∀ x ∈ z a, aevalId c^(-a) • f (r ⊗ₜ x) ∈ N) {w} (hw:w ∈ smFunc c z) :
    f w ∈ N := by
  have:smFunc c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
/-- f.baseChange属于smFunc c z' -/
theorem baseChangeMem3 (f:Module.End K W) (hf: ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw:w ∈ smFunc c z) :
    f.baseChange (RatFunc K) w ∈ smFunc c z' :=
  nMem5 _ _ (fun a _ hr x hx => evalMem3 a hr (hf a x hx)) hw
/-- aevalId c^R•w属于smFunc2 -/
theorem evalOnePt2 {R:ℕ} (hz: ∀ a:ℤ, (R:ℤ) < a → z a = ⊥) {w} (hw:w ∈ smFunc c z) :
    aevalId c^R • w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K W) := by
  refine nMem5 (aevalId c^R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R:ℤ) a with ha | ha
  · obtain rfl:x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (evalNeZero c)]
    exact nMapMem (evalOnePt c (by omega)) (smSpanMem hr trivial)
/-- 整数运算证积属于psIdl -/
theorem evalOnePt4 (anti:Antitone z) {a:ℤ} {φ:Module.Dual K W} (hφ: ∀ x ∈ z a, φ x = 0) {w}
    (hw:w ∈ smFunc c z):aevalId c^(a-1)*co φ w ∈ psIdl (c:OnePoint K) := by
  refine nMem5 (aevalId c^(a-1) • co φ) (Subalgebra.toSubmodule (psIdl c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (evalNeZero c), ratEqMulEq]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (psIdl _).mul_mem (evalOnePt c (by omega)) ((psIdl _).smul_mem hr _)
end smFunc
/-- 要求mvPS2含node及off -/
structure mvPS2 {k:ℕ} (b:Fin k → K) (z:Fin k → ℤ → Submodule K W) (c:ℤ) (w:RatFunc K ⊗[K] W):Prop where
  node: ∀ v, w ∈ smFunc (b v) (z v)
  off: ∀ s:K, (∀ v, s ≠ b v) → w ∈ smFunc2 (s:OnePoint K) (⊤ : Submodule K W)
  infty:(RatFunc.X:RatFunc K)^c • w ∈ smFunc2 OnePoint.infty (⊤ : Submodule K W)
namespace mvPS2
variable {k:ℕ} {b:Fin k → K} {z:Fin k → ℤ → Submodule K W} {c c':ℤ} {w:RatFunc K ⊗[K] W}
/-- 改写得mvPS2 b z c' w -/
theorem normLeSingle (h:mvPS2 b z c w) (hc:c' ≤ c):mvPS2 b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := nMapMem (ratOnePt2 (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
/-- 用baseChangeMem推出mvPS2 -/
theorem baseChangeA (h:mvPS2 b z c w) (f:Module.End K W) (hf: ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    mvPS2 b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => baseChangeMem3 f (hf v) (h.node v),
    fun s hs => baseChangeMem (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact baseChangeMem (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end mvPS2
/-- 取所给向量张成的子模 -/
def gen {k:ℕ} (b:Fin k → K) (z:Fin k → ℤ → Submodule K W) (c:ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | mvPS2 b z c w}
end APF.ResGeo.RatOnePt
end
end

/- P.M49038 -/
section
namespace APF.ResGeo.SubChooseEq
variable (K:Type) [Field K] (p:ℕ) [Fact p.Prime] [CharP K p]
/-- 由add_choose_eq推得pow88 -/
theorem pow88 (m:ℤ) {J n:ℕ} (hn:n < p^J) :
    ((Ring.choose (m+(p^J:ℕ)) n:ℤ):K) = ((Ring.choose m n:ℤ):K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hNeA
    have hab:a+b = n := by simpa using hab
    have hb:b ≠ 0 := by
      rintro rfl
      exact hNeA (by simpa using hab)
    have hdvd:p ∣ (p^J).choose b := (Fact.out:p.Prime).dvd_choose_pow hb (by omega)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast, (CharP.cast_eq_zero_iff K p _).2 hdvd, mul_zero]
  · simp
/-- 由mul_succ推得pow128 -/
theorem pow128 (m:ℤ) {J n:ℕ} (hn:n < p^J) (k:ℕ) :
    ((Ring.choose (m+(p^J*k:ℕ)) n:ℤ):K) = ((Ring.choose m n:ℤ):K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, pow88 K p _ hn, ih]
/-- 对j归纳证明pow219 -/
theorem pow219 (m j i:ℕ):((m.choose (p^j*i):ℕ):K) = ((m/p^j).choose i:ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have hp:0 < p := (Fact.out:p.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := p^(j+1)*i) (p := p)
    rw [show p^(j+1)*i = p*(p^j*i) by ring, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp] at h
    rw [show p^(j+1)*i = p*(p^j*i) by ring, (CharP.natCast_eq_natCast K p).2 h, ih,
      Nat.div_div_eq_div_mul, pow_succ']
/-- 由natCast_ediv推得pow115 -/
theorem pow115 (m:ℤ) (j i:ℕ) :
    ((Ring.choose m (p^j*i):ℤ):K) = ((Ring.choose (m/(p^j:ℕ)) i:ℤ):K) := by
  have hp:1 < p := (Fact.out:p.Prime).one_lt
  have hj:0 < p^j := by positivity
  have hi:i < p^i := Nat.lt_pow_self hp
  have hji:p^j*i < p^(j+i) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hi hj
  obtain ⟨m', hm'⟩: ∃ m':ℕ, (m':ℤ) = m+(p^(j+i)*m.natAbs:ℕ) := by
    refine ⟨_, Int.toNat_of_nonneg ?_⟩
    have:m.natAbs ≤ p^(j+i)*m.natAbs := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hdivAux:((m'/p^j:ℕ):ℤ) = m/(p^j:ℕ)+(p^i*m.natAbs:ℕ) := by
    rw [Int.natCast_ediv, hm', pow_add, mul_assoc, Nat.cast_mul, Int.add_mul_ediv_left _ _ (by exact_mod_cast hj.ne')]
  rw [← pow128 K p m hji m.natAbs, ← pow128 K p _ hi m.natAbs, ← hm', ← hdivAux,
    Ring.choose_natCast, Ring.choose_natCast, Int.cast_natCast, Int.cast_natCast, pow219]
end APF.ResGeo.SubChooseEq
end

/- P.M41742 -/
section
open Matrix
noncomputable section
namespace APF
universe u
variable {K:Type} [Field K] {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 选取矩阵使t*b*t=t -/
theorem mulEqT2 (t:Matrix μ κ K): ∃ b:Matrix κ μ K, t*b*t = t := by
  classical
  obtain ⟨g, hg⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have h₁ := congrArg Subtype.val (LinearMap.congr_fun hg (t.mulVecLin.rangeRestrict x))
  have h₂ := LinearMap.congr_fun hg' (t.mulVecLin.rangeRestrict x)
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg t.mulVecLin h₂).trans h₁
/-- 选取矩阵使s*a+b*t=1 -/
theorem fEqCoeff [DecidableEq κ] {s:Matrix κ ι K} {t:Matrix μ κ K}
    (h: ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x): ∃ (a:Matrix ι κ K) (b:Matrix κ μ K), s*a+b*t = 1 := by
  obtain ⟨b, hb⟩ := mulEqT2 t
  have h₀:t*(1-b*t) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb, sub_self]
  choose a ha using fun j => h (fun i => (1-b*t:Matrix κ κ K) i j) (funext fun m => congrFun₂ h₀ m j)
  refine ⟨Matrix.of fun i j => a j i, b, eq_sub_iff_add_eq.1 ?_⟩
  ext i j
  exact congrFun (ha j) i
namespace SMS.Sub
variable {M:SMS.{u} K}
/-- 将comap的底元值化为map -/
theorem comapEqTop2 {s:Matrix κ ι K} {t:Matrix μ κ K} (h₀:t*s = 0)
    (h: ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x):comap t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := fEqCoeff h
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx':arAct M.W t x = 0 := hx
    have := arEqEval (R := K) x
    rw [← hab, arAct5, arActE, arActE, hx', map_zero, add_zero] at this
    exact ⟨_, trivial, this⟩
  · rintro _ ⟨y, -, rfl⟩
    change arAct M.W t (arAct M.W s y) = 0
    rw [arAct4, h₀, arEqZero]
/-- 化简证逆像为底元 -/
theorem comapEqBot4 {t:Matrix μ κ K} (h: ∀ x, t *ᵥ x = 0 → x = 0):comap t (⊥ : M.Sub μ) = ⊥ := by
  rw [comapEqTop2 (s := (0:Matrix κ Unit K)) (Matrix.mul_zero t) fun x hx => ⟨0, by simp [h x hx]⟩,
    matEqBot]
/-- 改写证映射为顶元 -/
theorem subEqTop10 {s:Matrix κ ι K} (h:Function.Surjective s.mulVec):map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← comapEqTop2 (t := (0:Matrix Unit κ K)) (Matrix.zero_mul s) fun x _ => h x, comapEqTop]
end SMS.Sub
end APF
end
end

/- P.M17207 -/
section
namespace ExpBd.DepSmall
/-- 清分母时用1/(m:ℝ)控制和 -/
theorem powBd525 (k m:ℕ) (C γ N:ℝ) (hk:1 ≤ k) (injRingHom:k ≤ m)
    (hmN:1 ≤ m*N) (hC0Aux:0 ≤ C) (hC:C ≤ k*k) (hValueNonneg_24:0 ≤ γ) (hKBd4:γ ≤ k) :
    14*(m:ℝ)*((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6))/N +
      (|C-γ| + 2*C)*(2*(((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6)))) ≤
      1/(m:ℝ) := by
  have hk':(1:ℝ) ≤ k := by exact_mod_cast hk
  have hkm':(k:ℝ) ≤ m := by exact_mod_cast injRingHom
  have hm:0 < (m:ℝ) := by linarith
  have hN:0 < N := pos_of_mul_pos_right (one_pos.trans_le hmN) hm.le
  have hX: |C-γ| + 2*C ≤ 4*(m:ℝ)^2 := by
    have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩:C-γ ≤ C+γ ∧ γ-C ≤ C+γ)
    nlinarith
  have e:14*(m:ℝ)*((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6))/N +
      (|C-γ| + 2*C)*(2*(((35*m^3:ℕ):ℝ)*(1/(1200*(m:ℝ)^6)))) =
      (49/(m*N)+7*((|C-γ| + 2*C)/m^2))/(120*m) := by
    push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) hm, one_mul]
  have h1:49/(m*N) ≤ 49 := div_le_self (by norm_num) hmN
  have h2:(|C-γ| + 2*C)/m^2 ≤ 4 := (div_le_iff₀ (by positivity)).2 hX
  nlinarith
end ExpBd.DepSmall
end
