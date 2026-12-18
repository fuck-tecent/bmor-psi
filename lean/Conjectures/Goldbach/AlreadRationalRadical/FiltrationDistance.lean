import Conjectures.Goldbach.AlreadRationalRadical.GeodesicProjections

/-! 对阶梯函数的相对秩积分，研究所得距离的完备性以及截断与映射的交换。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M96915 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.IntgMes
/-- 选取μ满足IsFiniteMeasure -/
theorem isFinMes {F:ℝ → ℝ} {M:ℝ} (anti:Antitone F) (left: ∀ a, ContinuousWithinAt F (Iic a) a)
    (top:Tendsto F atTop (𝓝 0)) (bdd: ∀ a, F a ≤ M) :
    ∃ μ:Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg: ∀ a, 0 ≤ F a := fun a => anti.le_of_tendsto top a
  let f:StieltjesFunction ℝ :=
    { toFun := fun t => F (-t)
      mono' := fun s t h => anti (neg_le_neg h)
      right_continuous' := fun t =>
        (left (-t)).comp continuous_neg.continuousWithinAt fun s hs => show -s ≤ -t from neg_le_neg (show t ≤ s from hs) }
  have:IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le (C := M) fun t => by
    rw [abs_of_nonneg (nonneg (-t))]; exact bdd _
  refine ⟨f.measure.map Neg.neg, inferInstance, fun a => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, Measure.real,
    f.measure_Iic (top.comp tendsto_neg_atBot_atTop), sub_zero, ENNReal.toReal_ofReal (nonneg _)]
  exact congrArg F (neg_neg a)
/-- 选取函数Y满足Measurable -/
theorem smEqDep {Ω:Type*} [MeasurableSpace Ω] {E:ℚ → Set Ω} (hE: ∀ q, MeasurableSet (E q)) :
    ∃ Y:Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) → (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q:ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let Z:Ω → EReal := fun ω => ⨆ q:ℚ, if ω ∈ E q then ((q:ℝ):EReal) else ⊥
  have mZ:Measurable Z := Measurable.iSup fun q => Measurable.ite (hE q) measurable_const measurable_const
  refine ⟨fun ω => (Z ω).toReal, mZ.ereal_toReal, fun ω anti ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q => ?_⟩
  have low: ∀ q:ℚ, ω ∈ E q → ((q:ℝ):EReal) ≤ Z ω := fun q hq => le_iSup_of_le q (by rw [ite_eq_left hq])
  have high: ∀ q:ℚ, ω ∉ E q → Z ω ≤ ((q:ℝ):EReal) := fun q hq => iSup_le fun q' => by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (le_of_not_ge fun l => hq (anti _ _ l h)))
    · exact bot_le
  have real:((Z ω).toReal:EReal) = Z ω := EReal.coe_toReal
    ((high q₁ h₁).trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le (low q₀ h₀)).ne'
  refine ⟨fun hq => EReal.coe_le_coe_iff.1 (real ▸ low q hq), fun hq => by_contra fun h => ?_⟩
  exact hq.not_ge (EReal.coe_le_coe_iff.1 (real ▸ high q h))
/-- 用限制定义valE2 -/
def valE2:Measure ℝ := volume.restrict (Ioo 0 1)
/-- 验证valE2测度有限 -/
instance:IsFiniteMeasure valE2 := by unfold valE2; infer_instance
/-- 用外延性，将valE2值化为c -/
theorem valEqC {c:ℝ≥0∞} (hc:c ≤ 1):valE2 {u | ENNReal.ofReal u < c} = c := by
  have fin:c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  have le:c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
  have e:{u | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 c.toReal := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, (ENNReal.ofReal_lt_iff_lt_toReal h.2.1.le fin).1 h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le fin).2 h.2, h.1, h.2.trans_le le⟩⟩
  rw [valE2, Measure.restrict_apply (measurableSet_lt (by fun_prop) measurable_const), e, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal fin]
/-- 用条件集定义comapMap -/
def comapMap (m μ:Measure ℝ):Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}
/-- 推出MeasurableSet (comapMap m μ) -/
theorem msSet12 (m μ:Measure ℝ):MeasurableSet (comapMap m μ) :=
  measurableSet_lt (by fun_prop) ((m.measurable_rnDeriv μ).comp measurable_fst)
variable {μ:Measure ℝ} [IsFiniteMeasure μ]
/-- 用外延性，将prod值化为m A -/
theorem prod70 {m:Measure ℝ} (h:m ≤ μ) {A:Set ℝ} (hA:MeasurableSet A) :
    μ.prod valE2 (A ×ˢ univ ∩ comapMap m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (msSet12 m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with a ha
  by_cases haAAux:a ∈ A
  · rw [indicator_of_mem haAAux, ← valEqC ha]
    congr 1
    ext u
    simp [comapMap, haAAux]
  · rw [indicator_of_notMem haAAux]
    simp [haAAux, preimage]
/-- 改写得p∈comapMap m' μ -/
theorem pMem13 {m m':Measure ℝ} (h:m ≤ m') (h':m' ≤ μ) :
    ∀ᵐ p ∂μ.prod valE2, p ∈ comapMap m μ → p ∈ comapMap m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le m' h
  have le:m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (m.measurable_rnDeriv μ) fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans h')),
        Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h')]
      exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp hm using lt_of_lt_of_le hm hp
/-- 选取ν满足IsFiniteMeasure -/
theorem iciBd {m:ℝ → Measure ℝ} (le: ∀ b, m b ≤ μ) (anti:Antitone m)
    (low: ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high: ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν:Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod valE2
  let E:ℚ → Set (ℝ × ℝ) := fun q => comapMap (m q) μ
  have matrixSumApply: ∀ q, MeasurableSet (E q) := fun q => msSet12 _ _
  have MulIdentityMvPolynomialCondition: ∀ q, P (E q) = m q univ := fun q => by simpa using prod70 (le q) .univ
  obtain ⟨Y, divisorsImageInr, hY⟩ := smEqDep matrixSumApply
  have dec: ∀ᵐ p ∂P, ∀ q q', q ≤ q' → p ∈ E q' → p ∈ E q := by
    simp only [ae_all_iff]
    exact fun q q' h => pMem13 (anti (Rat.cast_le.2 h)) (le q)
  have some: ∀ᵐ p ∂P, ∃ q, p ∈ E q := by
    have full:P univ ≤ P (⋃ q, E q) := by
      have:P univ = μ univ := by simp [P, ← univ_prod_univ, valE2]
      refine this.le.trans (low _ fun b => ?_)
      obtain ⟨q, hq⟩ := exists_rat_lt b
      exact (anti hq.le univ).trans ((MulIdentityMvPolynomialCondition q).ge.trans (measure_mono (subset_iUnion E q)))
    have := (ae_eq_univ_iff_measure_eq (.iUnion fun q => (matrixSumApply q).nullMeasurableSet)).2
      (le_antisymm (measure_mono (subset_univ _)) full)
    filter_upwards [this] with p hp using mem_iUnion.1 (hp.mpr (mem_univ p):p ∈ ⋃ q, E q)
  have none: ∀ᵐ p ∂P, ∃ q, p ∉ E q := by
    have null:P (⋂ q, E q) = 0 := high _ fun b => by
      obtain ⟨q, hq⟩ := exists_rat_gt b
      exact (measure_mono (iInter_subset E q)).trans ((MulIdentityMvPolynomialCondition q).le.trans (anti hq.le univ))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with p hp using by simpa using hp
  have good: ∀ᵐ p ∂P, ∀ q:ℚ, (p ∈ E q → q ≤ Y p) ∧ (q < Y p → p ∈ E q) := by
    filter_upwards [dec, some, none] with p h₁ h₂ h₃ using hY p h₁ h₂ h₃
  have addMembership:Measurable fun p:ℝ × ℝ => (p.1, Y p) := measurable_fst.prodMk divisorsImageInr
  refine ⟨P.map fun p => (p.1, Y p), inferInstance, fun A hA b => ?_⟩
  rw [Measure.map_apply addMembership (hA.prod measurableSet_Ici)]
  constructor
  ·
    obtain ⟨u, mono, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto b
    let S:ℕ → Set (ℝ × ℝ) := fun n => (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici (u n:ℝ))
    have inter:(fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici b) = ⋂ n, S n := by
      ext p
      simp only [S, mem_preimage, mem_prod, mem_Ici, mem_iInter]
      exact ⟨fun h n => ⟨h.1, (lt n).le.trans h.2⟩, fun h => ⟨(h 0).1, le_of_tendsto' lim fun n => (h n).2⟩⟩
    have dec:Antitone S := fun i j h =>
      preimage_mono (prod_mono le_rfl (Ici_subset_Ici.2 (Rat.cast_le.2 (mono.monotone h))))
    rw [inter, dec.measure_iInter (fun n => (addMembership (hA.prod measurableSet_Ici)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => (anti (lt n).le A).trans ((prod70 (le _) hA).ge.trans (measure_mono_ae ?_))
    filter_upwards [good] with p hp h using ⟨h.1.1, (hp (u n)).1 h.2⟩
  · intro c hc
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
    refine le_trans (measure_mono_ae ?_) ((prod70 (le q) hA).le.trans (anti hq.le A))
    filter_upwards [good] with p hp h using ⟨⟨h.1, trivial⟩, (hp q).2 (hq'.trans_le h.2)⟩
end APF.IntgMes
end
end

/- P.M95557 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 由limUnder构造ultralimit -/
def ultralimit {I:Type*} (𝒰:Ultrafilter I) (f:I → ℝ):ℝ := limUnder (𝒰:Filter I) f
/-- 由单调性证f的收敛性 -/
theorem tendstoTendstoGt {I:Type*} (𝒰:Ultrafilter I) {f:I → ℝ} {C:ℝ} (h: ∀ᶠ i in (𝒰:Filter I), |f i| ≤ C) :
    Tendsto f 𝒰 (𝓝 (ultralimit 𝒰 f)) := by
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.2 (h.mono fun _ hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨a, ha⟩
section
variable {I:Type*} {𝒰:Ultrafilter I} {f g:I → ℝ}
/-- 推出ultralimit 𝒰 f=a -/
theorem subEqZeroAbsNonposIffGt {a:ℝ} (h:Tendsto f 𝒰 (𝓝 a)):ultralimit 𝒰 f = a := h.limUnder_eq
/-- 化简证f换成g不改变ultralimit -/
theorem tendstoGtE (h:f =ᶠ[𝒰] g):ultralimit 𝒰 f = ultralimit 𝒰 g := by simp only [ultralimit, limUnder, map_congr h]
/-- 将ultralimit值化为a -/
@[simp] theorem tendstoGtEqC (a:ℝ):ultralimit 𝒰 (fun _ => a) = a := subEqZeroAbsNonposIffGt tendsto_const_nhds
end
/-- 选取函数m控制n -/
private theorem exFilter7 {I:Type*} (𝒰:Ultrafilter I) (p:ℕ → I → Prop)
    (hp: ∀ n, ∀ᶠ i in (𝒰:Filter I), p n i): ∃ m:I → ℕ∞, (∀ n:ℕ, ∀ᶠ i in (𝒰:Filter I), n ≤ m i) ∧
      ∀ i, ∀ n:ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n:ℕ) (_: ∀ k < n, p k i), (n:ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · have hallAux: ∀ᶠ i in (𝒰:Filter I), ∀ k ∈ Set.Iio n, p k i :=
      (eventually_all_finite (Set.finite_Iio n)).2 fun k _ => hp k
    exact hallAux.mono fun i hi => le_iSup₂_of_le (f := fun (n:ℕ) (_: ∀ k < n, p k i) => (n:ℕ∞)) n hi le_rfl
  · obtain ⟨n', hn'⟩ := lt_iSup_iff.1 hn
    obtain ⟨hp', hlt⟩ := lt_iSup_iff.1 hn'
    exact hp' n (Nat.cast_lt.1 hlt)
/-- 选取函数m控制n -/
theorem exFilter3 {I:Type*} (𝒰:Ultrafilter I) (p:ℕ → I → Prop)
    (hp: ∀ n, ∀ᶠ i in (𝒰:Filter I), p n i): ∃ m:I → ℕ∞, (∀ n:ℕ, ∀ᶠ i in (𝒰:Filter I), n ≤ m i) ∧
      ∀ i, ∀ n:ℕ, n < m i → p n i := exFilter7 𝒰 p hp
end APF
end
end

/- P.M81685 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- L2F含阶梯值及anti -/
structure L2F (L:Type*) [CRL L] where
  step:ℝ → L
  anti:Antitone step
  left: ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top: ⨆ a, step a = ⊤
  bot: ⨅ a, step a = ⊥
  integrableOn_Ioi_mul_val:IntegrableOn (fun a => a*val (step a)) (Set.Ioi 0)
  integrableOn_Iio_mul_sub_val:IntegrableOn (fun a => a*(totalRank L-val (step a))) (Set.Iio 0)
/-- 分情形得x=y -/
theorem L2F.ext {L:Type*} [CRL L]
    {x y:L2F L} (h:x.step = y.step):x = y := by
  cases x; cases y; cases h; rfl
/-- 要求IsL2Fil含anti及左分量 -/
structure IsL2Fil {L:Type*} [CRL L] (step:ℝ → L):Prop where
  anti:Antitone step
  left: ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top: ⨆ a, step a = ⊤
  bot: ⨅ a, step a = ⊥
  integrableOn_Ioi_mul_val:IntegrableOn (fun a => a*val (step a)) (Set.Ioi 0)
  integrableOn_Iio_mul_sub_val:IntegrableOn (fun a => a*(totalRank L-val (step a))) (Set.Iio 0)
namespace L2F
variable {L:Type*} [CRL L]
/-- 以s为首项构造ofIsFil -/
abbrev ofIsFil (s:ℝ → L) (h:IsL2Fil s):L2F L := ⟨s, h.anti, h.left, h.top, h.bot, h.integrableOn_Ioi_mul_val, h.integrableOn_Iio_mul_sub_val⟩
/-- 子模系中有IsL2Fil x.step -/
theorem stepA4 (x:L2F L):IsL2Fil x.step := ⟨x.anti, x.left, x.top, x.bot, x.integrableOn_Ioi_mul_val, x.integrableOn_Iio_mul_sub_val⟩
/-- 用积分定义integratedRank -/
def integratedRank (x y:L2F L) (r:ℝ):ℝ := ∫ a, RLat.rel (x.step a) (y.step (a-r))
/-- 定义l2Dist -/
def l2Dist (x y:L2F L):ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedRank x y r+integratedRank y x r))
end L2F
end APF
end
end

/- P.M29834 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.LeInfLeSup
open RLat CRL
/-- 要求LimTopAnti含lim及int -/
structure LimTopAnti (w:ℝ → ℝ):Prop where
  lim:Tendsto w atTop (𝓝 0)
  int: ∃ r, IntegrableOn (fun a => a*w a) (Ioi r)
/-- 构造LimTopAnti所需见证 -/
theorem LimTopAnti.aevalIff:LimTopAnti fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩
/-- 化简传递LimTopAnti条件 -/
theorem LimTopAnti.add {u w:ℝ → ℝ} (hu:LimTopAnti u) (hw:LimTopAnti w):LimTopAnti fun a => u a+w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))
/-- 用const_mul推出LimTopAnti -/
theorem LimTopAnti.algMapA6 {w:ℝ → ℝ} (hw:LimTopAnti w) (C:ℝ):LimTopAnti fun a => C*w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C
/-- 清分母传递LimTopAnti条件 -/
theorem LimTopAnti.evalLePow {w:ℝ → ℝ} (hw:LimTopAnti w) {k:ℝ} (hk:0 < k):LimTopAnti fun a => w (a/k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r*k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a*w a) (r*k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp
/-- 由单调性证Ioi可积 -/
theorem LimTopAnti.intOnGtIoc {v w:ℝ → ℝ} (hw:LimTopAnti w) (anti:Antitone v) (nonneg: ∀ a, 0 ≤ v a)
    (le: ∀ᶠ a in atTop, v a ≤ w a):IntegrableOn (fun a => a*v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR:0 ≤ R := le_max_left _ _
  have hrR:r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have normAddLe:t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have opTgt:IntegrableOn (fun a => a*v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have signE:IntegrableOn (fun a => a*v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀:0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (normAddLe.trans (le_of_lt ha))) ha₀
  refine (opTgt.union signE).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h
variable {L:Type*} [CRL L]
/-- 化简证Iio可积 -/
theorem intOnIff (v:ℝ → ℝ) :
    IntegrableOn (fun a => a*v a) (Iio 0) ↔ IntegrableOn (fun a => a*v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg
/-- 构造LimTopAnti所需见证 -/
theorem stepGt7 (x:L2F L):LimTopAnti fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrableOn_Ioi_mul_val⟩
  have := tendstoGtTop6 x.anti
  rwa [x.bot, val_bot] at this
/-- 用iSup_comp推出LimTopAnti -/
theorem stepGt15 (x:L2F L):LimTopAnti fun a => totalRank L-val (x.step (-a)) := by
  refine ⟨?_, 0, (intOnIff _).1 x.integrableOn_Iio_mul_sub_val⟩
  have mono:Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top: ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendstoGtTop7 mono).const_sub (totalRank L)
  rwa [top, totalRank, sub_self] at this
/-- 要求⨅ b∈Iio a,s b≤s a -/
def Iio2 (s:ℝ → L):Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a
/-- 双向比较得IsL2Fil s -/
theorem antiLeAntisymm {s:ℝ → L} (anti:Antitone s) (left:Iio2 s) {u w:ℝ → ℝ} (hu:LimTopAnti u)
    (hw:LimTopAnti w) (hi: ∀ᶠ a in atTop, val (s a) ≤ u a) (lo: ∀ᶠ a in atTop, totalRank L-val (s (-a)) ≤ w a) :
    IsL2Fil s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine aEqTop (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (strictMonotoneLe (le_iSup s (-a))) _
  bot := aEqBot (ge_of_tendsto hu.lim (hi.mono fun a ha => (strictMonotoneLe (iInf_le s a)).trans ha))
  integrableOn_Ioi_mul_val := hu.intOnGtIoc (fun _ _ h => strictMonotoneLe (anti h)) (fun _ => padicNonneg _) hi
  integrableOn_Iio_mul_sub_val := (intOnIff fun a => totalRank L-val (s a)).2 <|
    hw.intOnGtIoc (fun _ _ h => sub_le_sub_left (strictMonotoneLe (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (leTopNonnegLe _)) lo
/-- 由单调性得IsL2Fil s -/
theorem antiStepGt {s:ℝ → L} (anti:Antitone s) (left:Iio2 s) (x y:L2F L) {k:ℝ} (hk:0 < k)
    (hi: ∀ᶠ a in atTop, s a ≤ x.step (a/k)) (lo: ∀ᶠ a in atTop, y.step (-(a/k)) ≤ s (-a)):IsL2Fil s :=
  antiLeAntisymm anti left ((stepGt7 x).evalLePow hk) ((stepGt15 y).evalLePow hk) (hi.mono fun _ h => strictMonotoneLe h)
    (lo.mono fun _ h => sub_le_sub_left (strictMonotoneLe h) _)
/-- 由单调性得IsL2Fil s -/
theorem antiEvalIff {s:ℝ → L} (anti:Antitone s) (left:Iio2 s)
    (hi: ∀ᶠ a in atTop, s a = ⊥) (lo: ∀ᶠ a in atTop, s (-a) = ⊤):IsL2Fil s :=
  antiLeAntisymm anti left .aevalIff .aevalIff (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, totalRank, sub_self])
/-- 子模系中有Iio2 s -/
theorem iioH {s:ℝ → L} (h: ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a):Iio2 s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb
/-- 分情形证最终有b≤c↔a≤c -/
theorem iffLeGtUpwards (a c:ℝ): ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge
/-- 改写得S≤x.step a -/
theorem sLeStep (x:L2F L) {S:L} {a:ℝ} (h: ∀ b < a, S ≤ x.step b):S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h
/-- 验证子模系的Directed -/
theorem directedGtStep (x:L2F L) (a:ℝ):Directed (· ≥ ·) fun b:Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h
/-- 把x.step a化为下确界 -/
theorem stepEqIio3 (x:L2F L) (a:ℝ):x.step a = ⨅ b:Iio a, x.step b := by
  rw [x.left a, iInf_subtype']
/-- 构造IsL2Fil所需见证 -/
theorem stepGt14 (x:L2F L) {g:ℝ → ℝ} (mono:Monotone g) (left: ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k:ℝ} (hk:0 < k) (hi: ∀ᶠ a in atTop, a/k ≤ g a) (lo: ∀ᶠ a in atTop, g (-a) ≤ -(a/k)) :
    IsL2Fil fun a => x.step (g a) := by
  refine antiStepGt (x.anti.comp_monotone mono) (fun a => sLeStep x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)
end APF.LeInfLeSup
end
end

/- P.M39137 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.LeInfLeSup
open RLat CRL
variable {L:Type*} [CRL L]
/-- 分类时用c控制IsL2Fil -/
theorem iioUpwards (c:ℝ):IsL2Fil (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  refine antiEvalIff (fun a b h => ?_) (iioH fun a => ?_) ?_ ?_
  · by_cases hb:b ≤ c
    · simp [h.trans hb]
    · simp [hb]
  · filter_upwards [iffLeGtUpwards a c] with b hb
    simp [hb]
  · filter_upwards [eventually_gt_atTop c] with a ha
    simp [ha.not_ge]
  · filter_upwards [eventually_ge_atTop (-c)] with a ha
    simp [neg_le.1 ha]
/-- 分类估计IsL2Fil的上界 -/
theorem botGt2 (S:L):IsL2Fil fun a:ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  refine antiEvalIff (fun a b h => ?_) (iioH fun a => ?_) ?_ ?_
  · by_cases ha:a ≤ 0
    · simp [ha]
    · have hb: ¬ b ≤ 0 := fun hb => ha (h.trans hb)
      by_cases hb₁:b ≤ 1
      · simp [ha, hb, hb₁, h.trans hb₁]
      · simp [hb, hb₁]
  · filter_upwards [iffLeGtUpwards a 0, iffLeGtUpwards a 1] with b hb₀ hb₁
    simp [hb₀, hb₁]
  · filter_upwards [eventually_gt_atTop 1] with a ha
    simp [ha.not_ge, (one_pos.trans ha).not_ge]
  · filter_upwards [eventually_ge_atTop 0] with a ha
    simp [ha]
/-- 用iSup₂_mono推出IsL2Fil -/
theorem stepGt3 {ι:Type*} (s:Finset ι) (S:ι → L) (β:ι → ℝ) (h: ⨆ i ∈ s, S i = ⊤) :
    IsL2Fil fun a => ⨆ i ∈ s, ⨆ _:a ≤ β i, S i := by
  refine antiEvalIff (fun a b hab => ?_) (iioH fun a => ?_) ?_ ?_
  · exact iSup₂_mono fun i _ => iSup_const_mono hab.trans
  · filter_upwards [(eventually_all_finset s).2 fun i _ => iffLeGtUpwards a (β i)] with b hb
    exact iSup₂_mono fun i hi => iSup_const_mono (hb i hi).1
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact iSup₂_eq_bot.2 fun i hi => iSup_neg (ha i hi).not_ge
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    rw [← h]
    exact iSup_congr fun i => iSup_congr fun hi => iSup_pos (neg_le.1 (ha i hi))
/-- 构造IsL2Fil所需见证 -/
theorem stepGt12 (x:L2F L) (c:ℝ):IsL2Fil fun a => x.step (a-c) := by
  refine stepGt14 x (fun a b h => sub_le_sub_right h c) (fun a b hb => ⟨b+c, by linarith, by simp⟩)
    two_pos ?_ ?_
  · filter_upwards [eventually_ge_atTop (2*c)] with a ha
    linarith
  · filter_upwards [eventually_ge_atTop (-(2*c))] with a ha
    linarith
/-- 构造IsL2Fil所需见证 -/
theorem stepGt9 (x:L2F L) {t:ℝ} (ht:0 < t):IsL2Fil fun a => x.step (a/t) :=
  stepGt14 x (fun _ _ h => div_le_div_of_nonneg_right h ht.le)
    (fun _ b hb => ⟨b*t, (lt_div_iff₀ ht).1 hb, by rw [mul_div_cancel_right₀ _ ht.ne']⟩) ht
    (.of_forall fun _ => le_rfl) (.of_forall fun a => (neg_div t a).le)
/-- 构造IsL2Fil所需见证 -/
theorem stepGt17 {δ:ℝ} (θ:ℝ) (hδ:0 < δ) (x:L2F L) :
    IsL2Fil fun a => x.step (θ+δ * ⌈(a-θ)/δ⌉) := by
  have up (a:ℝ):a ≤ θ+δ * ⌈(a-θ)/δ⌉ := by
    have := (div_le_iff₀' hδ).1 (Int.le_ceil ((a-θ)/δ))
    linarith
  have down (a:ℝ):θ+δ * ⌈(a-θ)/δ⌉ < a+δ := by
    have := (lt_div_iff₀' hδ).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((a-θ)/δ)))
    linarith
  refine stepGt14 x (fun a b h => ?_) (fun a b _ => ?_) two_pos ?_ ?_
  · gcongr
  · obtain ⟨c, hc, hca⟩ := exists_between (sub_lt_iff_lt_add.2 (down a))
    have: ⌈(a-θ)/δ⌉ - 1 < ⌈(c-θ)/δ⌉ := by
      rw [Int.lt_ceil, lt_div_iff₀' hδ]
      push_cast
      linarith
    have:(⌈(a-θ)/δ⌉ : ℝ) ≤ ⌈(c-θ)/δ⌉ := by exact_mod_cast Int.sub_one_lt_iff.1 this
    exact ⟨c, hca, by nlinarith⟩
  · filter_upwards [eventually_ge_atTop 0] with a ha
    linarith [up a]
  · filter_upwards [eventually_ge_atTop (2*δ)] with a ha
    linarith [down (-a)]
/-- 化简验证IsL2Fil -/
theorem stepGt16 {L':Type*} [CRL L'] {f:L → L'} (hf:Monotone f) {C:ℝ}
    (hvAux: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ C*(val a-val b)) (ht:f ⊤ = ⊤) (hb:f ⊥ = ⊥) (x:L2F L) :
    IsL2Fil fun a => f (x.step a) := by
  refine antiLeAntisymm (hf.comp_antitone x.anti) (fun a => ?_) ((stepGt7 x).algMapA6 C)
    ((stepGt15 x).algMapA6 C) (.of_forall fun a => ?_) (.of_forall fun a => ?_)
  · rw [stepEqIio3 x a, directedSupEq hf hvAux (directedGtStep x a), iInf_subtype']
  · simpa only [hb, val_bot, sub_zero] using hvAux (x.step a) ⊥ bot_le
  · simpa only [ht, totalRank] using hvAux ⊤ (x.step (-a)) le_top
/-- 用sup_le_sup推出IsL2Fil -/
theorem stepGt8 (x y:L2F L):IsL2Fil fun a => x.step a ⊔ y.step a := by
  refine antiLeAntisymm (x.anti.sup y.anti) (fun a => ?_) ((stepGt7 x).add (stepGt7 y)) (stepGt15 x)
    (.of_forall fun a => ?_) (.of_forall fun a => sub_le_sub_left (strictMonotoneLe le_sup_left) _)
  · rw [stepEqIio3 y a, supLeSupLeftSupLeSupRightEq (directedGtStep y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm (x.step a), stepEqIio3 x a, supLeSupLeftSupLeSupRightEq (directedGtStep x a)]
    refine le_iInf fun b => iInf₂_le_of_le (max b.1 c.1) (show max b.1 c.1 < a from max_lt b.2 c.2) ?_
    rw [sup_comm (y.step c)]
    exact sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))
  · linarith [val_sup_add_val_inf (x.step a) (y.step a), padicNonneg (x.step a ⊓ y.step a)]
/-- 用le_inf推出IsL2Fil -/
theorem stepGt10 (x y:L2F L):IsL2Fil fun a => x.step a ⊓ y.step a := by
  refine antiLeAntisymm (x.anti.inf y.anti) (fun a => ?_) (stepGt7 x) ((stepGt15 x).add (stepGt15 y))
    (.of_forall fun a => strictMonotoneLe inf_le_left) (.of_forall fun a => ?_)
  · exact le_inf (sLeStep x fun b hb => iInf₂_le_of_le b hb inf_le_left)
      (sLeStep y fun b hb => iInf₂_le_of_le b hb inf_le_right)
  · linarith [val_sup_add_val_inf (x.step (-a)) (y.step (-a)), leTopNonnegLe (x.step (-a) ⊔ y.step (-a))]
/-- 分类时用相反数控制IsL2Fil -/
theorem stepGt6 (A:ℝ) (x:L2F L) :
    IsL2Fil fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert stepGt8 (.ofIsFil _ (iioUpwards (-A))) (.ofIsFil _ (stepGt10 x (.ofIsFil _ (iioUpwards A)))) using 2 with a
  dsimp only
  split_ifs <;> simp
/-- 构造IsL2Fil所需见证 -/
theorem iioGt (x y:L2F L) :
    IsL2Fil fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c'-a) := by
  refine antiStepGt (fun a b h => biInf_mono fun c hc => lt_of_lt_of_le hc h) (fun c => ?_)
    (.ofIsFil _ (stepGt8 x y)) (.ofIsFil _ (stepGt10 x y)) four_pos ?_ ?_
  · refine le_iInf₂ fun c' hc' => ?_
    obtain ⟨b, hb, hbc⟩ := exists_between (mem_Iio.1 hc')
    exact iInf₂_le_of_le b hbc (iInf₂_le c' hb)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine iInf₂_le_of_le (c/2) (half_lt_self hc) (iSup_le fun a => ?_)
    rcases le_total a (c/4) with h | h
    · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)
    · exact inf_le_left.trans ((x.anti h).trans le_sup_left)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(c/4)) (inf_le_inf_left _ (y.anti ?_))
    linarith [mem_Iio.1 hc']
/-- 构造Iio2所需见证 -/
theorem iioGtStep {φ:ℝ → ℝ} (mono:Monotone φ) (x:L2F L) :
    Iio2 fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  have below {b:ℝ} (hb:φ b < a) :
      ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ ⨆ b' ∈ Ioi b, x.step b' := by
    obtain ⟨c, hc, hca⟩ := exists_between hb
    exact iInf₂_le_of_le c hca (biSup_mono fun b' hb' => mono.reflect_lt (hc.trans_le hb'))
  have hIioE {b:ℝ} (hb:φ b < a): ⨅ c ∈ Iio a, ⨆ b' ∈ {b' | c ≤ φ b'}, x.step b' ≤ x.step b :=
    (below hb).trans (iSup₂_le fun _ h => x.anti (le_of_lt h))
  rcases {b | a ≤ φ b}.eq_empty_or_nonempty with emp | ne
  · refine le_trans ?_ bot_le
    rw [← x.bot]
    exact le_iInf fun b => hIioE (not_le.1 (eq_empty_iff_forall_notMem.1 emp b))
  by_cases bdd:BddBelow {b | a ≤ φ b}
  · have ballContinuousAt := isGLB_csInf ne bdd
    rcases le_or_gt a (φ (sInf {b | a ≤ φ b})) with h | h
    · refine le_iSup₂_of_le _ h (sLeStep x fun b hb => hIioE (not_le.1 fun hab => hb.not_ge (ballContinuousAt.1 hab)))
    · refine (below h).trans (biSup_mono fun b hb => ?_)
      obtain ⟨c, hc, hcb⟩ := (isGLB_lt_iff ballContinuousAt).1 hb
      exact le_trans hc (mono hcb.le)
  · refine le_top.trans ?_
    rw [← x.top]
    refine iSup_le fun b => ?_
    obtain ⟨c, hc, hcb⟩ := not_bddBelow_iff.1 bdd b
    exact le_iSup₂_of_le c hc (x.anti hcb.le)
/-- 用iSup₂_le推出IsL2Fil -/
theorem cellGt {φ:ℝ → ℝ} (mono:Monotone φ) {C:ℝ} (rankLePow: ∀ a, |φ a| ≤ C*(1 + |a|)) (x:L2F L) :
    IsL2Fil fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC:0 ≤ C := by simpa using (abs_nonneg _).trans (rankLePow 0)
  have hk:0 < 2*C+1 := by linarith
  have small: ∀ᶠ a in atTop, |φ (a/(2*C+1))| < a ∧ |φ (-(a/(2*C+1)))| < a := by
    filter_upwards [eventually_gt_atTop (2*C)] with a ha
    have pos:0 ≤ a/(2*C+1) := div_nonneg (by linarith) hk.le
    have mulReal:C*(1+a/(2*C+1)) < a := by
      have:(2*C+1)*(a/(2*C+1)) = a := mul_div_cancel₀ a hk.ne'
      linarith
    refine ⟨(rankLePow _).trans_lt ?_, (rankLePow _).trans_lt ?_⟩
    · rwa [abs_of_nonneg pos]
    · rwa [abs_neg, abs_of_nonneg pos]
  refine antiStepGt (fun a b h => biSup_mono fun c hc => h.trans hc) (iioGtStep mono x) x x hk ?_ ?_
  · filter_upwards [small] with a ha
    exact iSup₂_le fun b hb => x.anti (mono.reflect_lt ((abs_lt.1 ha.1).2.trans_le hb)).le
  · filter_upwards [small] with a ha
    exact le_iSup₂_of_le _ (abs_lt.1 ha.2).1.le le_rfl
end APF.LeInfLeSup
end
end

/- P.M92571 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.LeInfLeSup
open RLat CRL
variable {L:Type*} [CRL L]
/-- 推出x.step a≤y.step a -/
theorem stepBd19 {x y:L2F L} {D:Set ℝ} (hD:Dense D) (h: ∀ a ∈ D, x.step a ≤ y.step a) (a:ℝ) :
    x.step a ≤ y.step a := by
  refine sLeStep y fun b hb => ?_
  obtain ⟨d, hd, hbdAux, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d hd).trans (y.anti hbdAux.le))
/-- 分情形得∃a,x.step a=⊤ -/
theorem stepEqTop6 {x:L2F L} (hx:(range x.step).Finite): ∃ a, x.step a = ⊤ := by
  obtain ⟨a, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ (by rwa [image_univ]) univ_nonempty
  refine ⟨a, top_le_iff.1 ?_⟩
  rw [← x.top]
  refine iSup_le fun b => ?_
  rcases le_total a b with h | h
  · exact x.anti h
  · exact hmax (mem_univ b) (x.anti h)
/-- 用上确界定义sSupStep -/
def sSupStep (x:L2F L) (S:L):ℝ := sSup {b | S ≤ x.step b}
/-- 反证证条件集为最大元 -/
theorem isGreatestLeStep (x:L2F L) {a:ℝ} (ha:x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (sSupStep x (x.step a)) := by
  have bdd:BddAbove {b | x.step a ≤ x.step b} := by
    by_contra h
    refine ha (le_bot_iff.1 ?_)
    rw [← x.bot]
    refine le_iInf fun b => ?_
    obtain ⟨c, hc, hbc⟩ := not_bddAbove_iff.1 h b
    exact le_trans hc (x.anti hbc.le)
  have lub := isLUB_csSup ⟨a, le_refl (x.step a)⟩ bdd
  refine ⟨sLeStep x fun b hb => ?_, lub.1⟩
  obtain ⟨c, hc, hbc⟩ := (lt_isLUB_iff lub).1 hb
  exact le_trans hc (x.anti hbc.le)
/-- 选取有限集满足a -/
theorem strictEqUniv {x:L2F L} (hx:(range x.step).Finite): ∃ B:Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨a₀, h₀⟩ := stepEqTop6 hx
  refine ⟨insert a₀ (hx.toFinset.image (sSupStep x)), ⟨a₀, by simp, h₀⟩, fun a ha => ?_⟩
  have h := isGreatestLeStep x ha
  exact ⟨_, by simp, h.2 (le_refl (x.step a)), h.1⟩
/-- 选取n满足StrictMono -/
theorem strictEqStep {x:L2F L} (hx:(range x.step).Finite): ∃ (n:ℕ) (β:Fin (n+1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _:a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨b₀, hb₀, top⟩, hB⟩ := strictEqUniv hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b₀, hb₀⟩)
  have gEqInl {b:ℝ} (hb:b ∈ B): ∃ i, B.orderEmbOfFin hn i = b := by
    rwa [← Finset.mem_coe, ← B.range_orderEmbOfFin hn] at hb
  refine ⟨n, B.orderEmbOfFin hn, (B.orderEmbOfFin hn).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨i, rfl⟩ := gEqInl hb₀
    exact top_le_iff.1 (top.ge.trans (x.anti ((B.orderEmbOfFin hn).monotone (Fin.zero_le i))))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha:x.step a = ⊥
    · exact ha.trans_le bot_le
    · obtain ⟨b, hb, hab, hle⟩ := hB a ha
      obtain ⟨i, rfl⟩ := gEqInl hb
      exact le_iSup₂_of_le i hab hle
end APF.LeInfLeSup
end
end

/- P.M59505 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
/-- 用c控制IsL2Fil -/
theorem iioUpwards (c:ℝ):IsL2Fil (L := L) fun a => if a ≤ c then ⊤ else ⊥ := LeInfLeSup.iioUpwards c
/-- 由ofIsFil构造const -/
def const (c:ℝ):L2F L := ofIsFil (fun a => if a ≤ c then ⊤ else ⊥) (iioUpwards c)
/-- 子模系中IsL2Fil的上界 -/
theorem botGt2 (S:L):IsL2Fil fun a:ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  LeInfLeSup.botGt2 S
/-- 由ofIsFil构造ofLatEl -/
def ofLatEl (S:L):L2F L := ofIsFil (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (botGt2 S)
/-- 验证子模系的IsL2Fil -/
theorem stepGt12 (x:L2F L) (c:ℝ):IsL2Fil fun a => x.step (a-c) := LeInfLeSup.stepGt12 x c
/-- 由ofIsFil构造shift -/
def shift (x:L2F L) (c:ℝ):L2F L := ofIsFil (fun a => x.step (a-c)) (stepGt12 x c)
/-- 分类求IsL2Fil的值 -/
theorem constE10 (t:ℝ≥0) (x:L2F L) :
    IsL2Fil fun a => if t = 0 then (const 0:L2F L).step a else x.step (a/t) := by
  by_cases ht:t = 0
  · simpa only [ht, ite_true] using (const 0:L2F L).stepA4
  · simpa only [ht, ite_false] using LeInfLeSup.stepGt9 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
/-- 由ofIsFil构造dilate -/
def dilate (t:ℝ≥0) (x:L2F L):L2F L :=
  ofIsFil (fun a => if t = 0 then (const 0:L2F L).step a else x.step (a/t)) (constE10 t x)
/-- 用相反数控制IsL2Fil -/
theorem stepGt6 (A:ℝ≥0) (x:L2F L) :
    IsL2Fil fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := LeInfLeSup.stepGt6 A x
/-- 由ofIsFil构造truncate -/
def truncate (A:ℝ≥0) (x:L2F L):L2F L :=
  ofIsFil (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (stepGt6 A x)
/-- 验证子模系的IsL2Fil -/
theorem stepGt17 (δ θ:ℝ) (hδ:0 < δ) (x:L2F L):IsL2Fil fun a => x.step (θ+δ * ⌈(a-θ)/δ⌉) :=
  LeInfLeSup.stepGt17 θ hδ x
/-- 由ofIsFil构造discretize -/
def discretize (δ θ:ℝ) (hδ:0 < δ) (x:L2F L):L2F L :=
  ofIsFil (fun a => x.step (θ+δ * ⌈(a-θ)/δ⌉)) (stepGt17 δ θ hδ x)
/-- 由单调性验证IsL2Fil -/
theorem stepGt19 {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
    (x:L2F L):IsL2Fil fun a => f (x.step a) :=
  LeInfLeSup.stepGt16 f.mono (C := 1) (fun a b _ => by rw [hvAux, hvAux, one_mul]) ht
    (CRL.aEqBot (by rw [hvAux, CRL.val_bot])) x
/-- 由ofIsFil构造mapRank -/
def mapRank {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤) (x:L2F L) :
    L2F L' := ofIsFil (fun a => f (x.step a)) (stepGt19 f hvAux ht x)
/-- 由单调性验证IsL2Fil -/
theorem stepGt16 {L':Type*} [CRL L'] (f:L →o L') (C:ℝ)
    (hvAux: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ C*(val a-val b)) (ht:f ⊤ = ⊤) (hb:f ⊥ = ⊥) (x:L2F L) :
    IsL2Fil fun a => f (x.step a) := LeInfLeSup.stepGt16 f.mono hvAux ht hb x
/-- 由ofIsFil构造stepStepGt -/
def stepStepGt {L':Type*} [CRL L'] (f:L →o L') (C:ℝ)
    (hvAux: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ C*(val a-val b)) (ht:f ⊤ = ⊤) (hb:f ⊥ = ⊥) (x:L2F L) :
    L2F L' := ofIsFil (fun a => f (x.step a)) (stepGt16 f C hvAux ht hb x)
/-- 验证子模系的IsL2Fil -/
theorem iioGt (x y:L2F L) :
    IsL2Fil fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c'-a) := LeInfLeSup.iioGt x y
/-- 由ofIsFil构造convolution -/
def convolution (x y:L2F L):L2F L := ofIsFil (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c'-a)) (iioGt x y)
/-- 要求PrimesPmin含mono及rankLePow -/
structure PrimesPmin (φ:ℝ → ℝ):Prop where
  mono:Monotone φ
  rankLePow: ∃ C, ∀ a, |φ a| ≤ C*(1 + |a|)
/-- 由单调性验证IsL2Fil -/
theorem cellGt {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L):IsL2Fil fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.rankLePow.elim fun _ hC => LeInfLeSup.cellGt h.mono hC x
/-- 由ofIsFil构造comp -/
def comp (φ:ℝ → ℝ) (h:PrimesPmin φ) (x:L2F L):L2F L := ofIsFil (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (cellGt h x)
/-- 验证子模系的IsL2Fil -/
theorem stepGt3 {ι:Type*} (s:Finset ι) (S:ι → L) (β:ι → ℝ) (h: ⨆ i ∈ s, S i = ⊤) :
    IsL2Fil fun a => ⨆ i ∈ s, ⨆ _:a ≤ β i, S i := LeInfLeSup.stepGt3 s S β h
/-- 由ofIsFil构造algIndepAlg -/
def algIndepAlg {ι:Type*} (s:Finset ι) (S:ι → L) (β:ι → ℝ) (h: ⨆ i ∈ s, S i = ⊤):L2F L :=
  ofIsFil (fun a => ⨆ i ∈ s, ⨆ _:a ≤ β i, S i) (stepGt3 s S β h)
/-- 验证子模系的IsL2Fil -/
theorem stepGt8 (x y:L2F L):IsL2Fil fun a => x.step a ⊔ y.step a := LeInfLeSup.stepGt8 x y
/-- 验证子模系的IsL2Fil -/
theorem stepGt10 (x y:L2F L):IsL2Fil fun a => x.step a ⊓ y.step a := LeInfLeSup.stepGt10 x y
/-- 赋予L2F L格结构 -/
instance:Lattice (L2F L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := L2F.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := ofIsFil _ (stepGt8 x y)
  inf x y := ofIsFil _ (stepGt10 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
/-- 由S和l构造isLocalFld -/
def isLocalFld (b a:L) [h:Fact (b ≤ a)]:L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
/-- 以乘1的积约束差 -/
theorem subLeMul5 (b a:L) [Fact (b ≤ a)] (S T:L) (h:T ≤ S) :
    val (isLocalFld b a S)-val (isLocalFld b a T) ≤ 1*(val S-val T) := by
  have evalBd := (RLat.relLeAddLe2 (T ⊓ a) (S ⊓ a) b).trans (RLat.relLeAddLe T S a)
  rw [RLat.subE3 h, RLat.subE3 (sup_le_sup_right (inf_le_inf_right a h) b)] at evalBd
  change val (S ⊓ a ⊔ b)-val b-(val (T ⊓ a ⊔ b)-val b) ≤ _
  linarith
/-- 由stepStepGt构造rkBd -/
def rkBd (b a:L) [h:Fact (b ≤ a)] (x:L2F L):L2F (Set.Icc b a) :=
  stepStepGt (isLocalFld b a) 1 (subLeMul5 b a)
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x
/-- 核对阶梯值与分段式相等 -/
theorem constEqBot (c a:ℝ):(const c:L2F L).step a = if a ≤ c then ⊤ else ⊥ := rfl
/-- 核对阶梯值与分段式相等 -/
theorem stepEqBot2 (S:L) (a:ℝ):(ofLatEl S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
/-- 推出(x.shift c).step a=x.step (a-c) -/
@[simp] theorem natAbsEqStep (x:L2F L) (c a:ℝ):(x.shift c).step a = x.step (a-c) := rfl
/-- 核对阶梯值与分段式相等 -/
theorem zEqCone (t:ℝ≥0) (x:L2F L) (a:ℝ) :
    (dilate t x).step a = if t = 0 then (const 0:L2F L).step a else x.step (a/t) := rfl
/-- 将阶梯值写作x.step值 -/
theorem evalIffEqStep {t:ℝ≥0} (ht:t ≠ 0) (x:L2F L) (a:ℝ):(dilate t x).step a = x.step (a/t) :=
  ite_eq_right ht
/-- 核对阶梯值与分段式相等 -/
theorem stepE (A:ℝ≥0) (x:L2F L) (a:ℝ) :
    (truncate A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
/-- 将阶梯值写作x.step值 -/
@[simp] theorem inlEqStep (δ θ:ℝ) (hδ:0 < δ) (x:L2F L) (a:ℝ) :
    (discretize δ θ hδ x).step a = x.step (θ+δ * ⌈(a-θ)/δ⌉) := rfl
/-- 按定义，将阶梯值写作f值 -/
@[simp] theorem stepE2 {L':Type*} [CRL L'] (f:L →o L') (hvAux) (ht) (x:L2F L) (a:ℝ) :
    (mapRank f hvAux ht x).step a = f (x.step a) := rfl
/-- 子模系中阶梯值为顶元 -/
theorem constEqTop2 {c a:ℝ} (h:a ≤ c):(const c:L2F L).step a = ⊤ := ite_eq_left h
/-- 子模系中阶梯值为底元 -/
theorem constEqBot3 {c a:ℝ} (h:c < a):(const c:L2F L).step a = ⊥ := ite_eq_right h.not_ge
/-- 推出(ofLatEl S).step a=⊤ -/
theorem stepEqTop (S:L) {a:ℝ} (h:a ≤ 0):(ofLatEl S).step a = ⊤ := ite_eq_left h
/-- 改写得(ofLatEl S).step a=S -/
theorem stepEqS (S:L) {a:ℝ} (h₀:0 < a) (h₁:a ≤ 1):(ofLatEl S).step a = S := by
  rw [stepEqBot2, ite_eq_right h₀.not_ge, ite_eq_left h₁]
/-- 线性组合得(ofLatEl S).step a=⊥ -/
theorem stepEqBot3 (S:L) {a:ℝ} (h:1 < a):(ofLatEl S).step a = ⊥ := by
  rw [stepEqBot2, ite_eq_right (by linarith), ite_eq_right h.not_ge]
/-- 逐点得x.shift 0=x -/
@[simp] theorem natAbsEqX (x:L2F L):x.shift 0 = x := by apply APF.L2F.ext; funext a; simp
/-- 逐点，将平移写作x.shift值 -/
theorem natAbsE (x:L2F L) (c d:ℝ):(x.shift c).shift d = x.shift (c+d) := by
  apply APF.L2F.ext; funext a; simp only [natAbsEqStep]; congr 1; ring
/-- 把阶梯值化为下确界 -/
theorem stepEqIio2 (x y:L2F L) (c:ℝ) :
    (convolution x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c'-a) := rfl
/-- 把阶梯值化为上确界 -/
theorem compstep (φ:ℝ → ℝ) (h:PrimesPmin φ) (x:L2F L) (a:ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
/-- 把阶梯值化为上确界 -/
theorem step50 {ι:Type*} (s:Finset ι) (S:ι → L) (β:ι → ℝ) (h) (a:ℝ) :
    (algIndepAlg s S β h).step a = ⨆ i ∈ s, ⨆ _:a ≤ β i, S i := rfl
/-- 按定义，把阶梯值化为并 -/
@[simp] theorem step23 (x y:L2F L) (a:ℝ):(x ⊔ y).step a = x.step a ⊔ y.step a := rfl
/-- 按定义，把阶梯值化为交 -/
@[simp] theorem step11 (x y:L2F L) (a:ℝ):(x ⊓ y).step a = x.step a ⊓ y.step a := rfl
/-- 用交与并展开 -/
theorem rkEqStep (b a:L) [Fact (b ≤ a)] (x:L2F L) (c:ℝ):((rkBd b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
/-- 逐点得x=y -/
theorem xEqY3 {x y:L2F L} {D:Set ℝ} (hD:Dense D) (h: ∀ a ∈ D, x.step a = y.step a):x = y :=
  L2F.ext (funext fun a => le_antisymm (LeInfLeSup.stepBd19 hD (fun b hb => (h b hb).le) a)
    (LeInfLeSup.stepBd19 hD (fun b hb => (h b hb).ge) a))
/-- 子模系中有x≤y -/
theorem cBd5 {x y:L2F L} {D:Set ℝ} (hD:Dense D) (h: ∀ a ∈ D, x.step a ≤ y.step a):x ≤ y :=
  LeInfLeSup.stepBd19 hD h
/-- 选取n满足StrictMono -/
theorem strictEqStep {x:L2F L} (hx:(Set.range x.step).Finite): ∃ (n:ℕ) (β:Fin (n+1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _:a ≤ β i, x.step (β i) :=
  LeInfLeSup.strictEqStep hx
section shift8
variable {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
include hvAux in
/-- 改写得f⊥=⊥ -/
theorem bot2:f ⊥ = ⊥ := CRL.aEqBot (by rw [hvAux, CRL.val_bot])
/-- 逐点，将mapRank值化为const c -/
theorem const6 (c:ℝ):mapRank f hvAux ht (const c) = const c := by
  apply APF.L2F.ext; funext a; simp only [stepE2, constEqBot, apply_ite f, ht, bot2 f hvAux]
/-- 将mapRank值化为ofLatEl (f S) -/
theorem stepIteEq (S:L):mapRank f hvAux ht (ofLatEl S) = ofLatEl (f S) := by
  apply APF.L2F.ext; funext a; simp only [stepE2, stepEqBot2, apply_ite f, ht, bot2 f hvAux]
/-- 逐点证mapRank与dilate换序 -/
theorem evalIffE8 (t:ℝ≥0) (x:L2F L):mapRank f hvAux ht (dilate t x) = dilate t (mapRank f hvAux ht x) := by
  apply APF.L2F.ext; funext a; simp only [stepE2, zEqCone, constEqBot, apply_ite f, ht, bot2 f hvAux]
/-- 逐点证mapRank与truncate换序 -/
theorem stepIteEq2 (A:ℝ≥0) (x:L2F L):mapRank f hvAux ht (truncate A x) = truncate A (mapRank f hvAux ht x) := by
  apply APF.L2F.ext; funext a; simp only [stepE2, stepE, apply_ite f, ht, bot2 f hvAux]
end shift8
end L2F
end APF
end
end

/- P.M87619 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {L:Type*} [CRL L]
/-- 改写核对c条件 -/
theorem directedGeLeInfLe {ι:Type*} [LinearOrder ι] [Nonempty ι] {u v:ι → L} (hu:Antitone u)
    (hvAux:Antitone v): ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CRL.supLeSupLeftSupLeSupRightEq hvAux.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CRL.supLeSupLeftSupLeSupRightEq hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (hvAux (le_max_left c d)) (hu (le_max_right c d))
/-- 由induction_on推得supBd -/
theorem supBd {ι κ:Type*} [LinearOrder ι] [Nonempty ι] {u:κ → ι → L}
    (hu: ∀ k, Antitone (u k)) (s:Finset κ): ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (directedGeLeInfLe (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h
/-- 要求CoeffH含strict及top -/
structure CoeffH (x:L2F L) {n:ℕ} (β:Fin (n+1) → ℝ):Prop where
  strict:StrictMono β
  top:x.step (β 0) = ⊤
  next: ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high: ∀ a, β (Fin.last n) < a → x.step a = ⊥
/-- 选取n使CoeffH x β -/
theorem strictEqUniv {x:L2F L} (hx:(range x.step).Finite): ∃ (n:ℕ) (β:Fin (n+1) → ℝ), CoeffH x β := by
  obtain ⟨n, β, strict, top, step⟩ := strictEqStep hx
  have none: ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h: ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi
/-- 选取a使x.step a=⊥ -/
theorem CoeffH.numEqOne {x:L2F L} {n:ℕ} {β:Fin (n+1) → ℝ} (h:CoeffH x β): ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩
/-- 分情形，把上确界化为交 -/
theorem CoeffH.stepEqUniv {x:L2F L} {n:ℕ} {β:Fin (n+1) → ℝ} (h:CoeffH x β) (y:L2F L) (c:ℝ) :
    ⨆ a, x.step a ⊓ y.step (c-a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c-β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c-β i)) (Finset.mem_univ i))
/-- 用y.step (c-b)控制下确界 -/
theorem iioLeStep (y:L2F L) (c b:ℝ): ⨅ c':Iio c, y.step (c'-b) ≤ y.step (c-b) := by
  rw [y.left (c-b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a+b, show a+b < c from lt_sub_iff_add_lt.1 ha⟩ (by simp)
/-- 把阶梯值化为上确界 -/
theorem step44 {x:L2F L} (hx:(range x.step).Finite) (y:L2F L) (c:ℝ) :
    (convolution x y).step c = ⨆ a, x.step a ⊓ y.step (c-a) := by
  obtain ⟨n, β, h⟩ := strictEqUniv hx
  rw [stepEqIio2]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.stepEqUniv]
  have:Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (supBd (u := fun i (c':Iio c) => x.step (β i) ⊓ y.step (c'-β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iioLeStep y c (β i))
/-- 改写得(convolution x y).step c∈S -/
theorem stepS {S:Sublattice L} {x y:L2F L} (hx:(range x.step).Finite) (hxS: ∀ a, x.step a ∈ S)
    (hyS: ∀ a, y.step a ∈ S) (c:ℝ):(convolution x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := strictEqUniv hx
  obtain ⟨a, ha⟩ := h.numEqOne
  rw [step44 hx, h.stepEqUniv]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
/-- 逐点证convolution的对称性 -/
theorem convolution_comm (x y:L2F L):convolution x y = convolution y x := by
  have mulReal: ∀ (x y:L2F L) (c:ℝ), ⨆ a, x.step a ⊓ y.step (c-a) ≤ ⨆ a, y.step a ⊓ x.step (c-a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c-a) (by rw [sub_sub_cancel, inf_comm])
  apply APF.L2F.ext; funext c
  simp only [stepEqIio2, (mulReal x y _).antisymm (mulReal y x _)]
end APF.L2F.IsUpperSnd
end
end

/- P.M50206 -/
section
noncomputable section
namespace APF
namespace RLat
variable {L:Type*} [Lattice L] [RLat L]
/-- 比较val在a和b处 -/
theorem strictMonotoneLe2 {a b:L} (h:a ≤ b):val a ≤ val b := RLat.strict.monotone h
/-- 线性组合，将rkDist化为和 -/
theorem add27 (a b:L):rkDist a b = val a+val b-2*val (a ⊓ b) := by
  have := RLat.val_sup_add_val_inf a b
  rw [rkDist]; linarith
/-- 子模系中有0≤rkDist a b -/
theorem valNonneg157 (a b:L):0 ≤ rkDist a b :=
  sub_nonneg.2 (strictMonotoneLe2 (inf_le_left.trans le_sup_left))
/-- 改写得|val a-val b|≤rkDist a b -/
theorem subBd33 (a b:L): |val a-val b| ≤ rkDist a b := by
  have h₁ := strictMonotoneLe2 (inf_le_left:a ⊓ b ≤ a)
  have h₂ := strictMonotoneLe2 (inf_le_right:a ⊓ b ≤ b)
  rw [add27, abs_le]
  constructor <;> linarith
/-- 用rkDist a b控制和 -/
theorem addBd330 (a b c:L):rkDist (a ⊔ c) (b ⊔ c)+rkDist (a ⊓ c) (b ⊓ c) ≤ rkDist a b := by
  have h₁:val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    strictMonotoneLe2 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂:val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    strictMonotoneLe2 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := RLat.val_sup_add_val_inf (a ⊔ b) c
  have h₄ := RLat.val_sup_add_val_inf (a ⊓ b) c
  rw [rkDist, rkDist, rkDist, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith
/-- 线性组合估计和的上界 -/
theorem addBd35 (a b a' b':L) :
    rkDist (a ⊔ a') (b ⊔ b')+rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b+rkDist a' b' := by
  have h₁ := addBd330 a b a'
  have h₂ := addBd330 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith
/-- 用rkDist a b控制两项之差 -/
theorem subBd30 (u a b:L): |val (u ⊓ a)-val (u ⊓ b)| ≤ rkDist a b := by
  have h₁ := addBd330 a b u
  have h₂ := valNonneg157 (a ⊔ u) (b ⊔ u)
  have h₃ := subBd33 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith
/-- 线性组合估计和的上界 -/
theorem addBd41 (u a b:L) :
    val (u ⊓ a)+val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b))+val (u ⊓ (a ⊓ b)) := by
  have h₁ := RLat.val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  have h₂:val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := strictMonotoneLe2 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith
/-- 用val b-val a控制差 -/
theorem subLeAdd (u:L) {a b:L} (h:a ≤ b):val (u ⊓ b)-val (u ⊓ a) ≤ val b-val a := by
  have h₁ := subBd30 u a b
  rw [subE3 h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁
end RLat
namespace CRL
variable {L:Type*} [CRL L]
/-- 子模系中有a=⊥ -/
theorem aEqBot2 {a:L} (h:val a ≤ 0):a = ⊥ :=
  (RLat.aEqB3 bot_le (h.trans_eq CRL.val_bot.symm)).symm
/-- 子模系中有a=⊤ -/
theorem aEqTop2 {a:L} (h:totalRank L ≤ val a):a = ⊤ := RLat.aEqB3 le_top h
end CRL
end APF
end
end

/- P.M74361 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.IntgMes
open RLat CRL
variable {L:Type*} [CRL L]
/-- 子模系中函数反单调 -/
theorem antitoneGtStep (S:L) (x:L2F L):Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => strictMonotoneLe (inf_le_inf_left S (x.anti h))
/-- 选取b控制val (x.step b) -/
theorem stepStrictBd3 (x:L2F L) (a:ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a)+ε := by
  have:Nonempty (Iio a) := nonempty_Iio_subtype
  have dir:Directed (· ≥ ·) fun b:Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have ballContinuousAt := isGLBGt dir
  rw [iInf_subtype'', ← x.left] at ballContinuousAt
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
/-- 由trans_le推得contGtStep -/
theorem contGtStep (S:L) (x:L2F L) (a:ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (antitoneGtStep S x hb)
  · obtain ⟨c, hc, lt⟩ := stepStrictBd3 x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [antitoneGtStep S x hb, subLeAdd S (x.anti hc.le)]
/-- 改写证极限为零 -/
theorem tendstoGtStep14 (S:L) (x:L2F L):Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := tendstoGtTop6 x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => padicNonneg _) (fun _ => strictMonotoneLe inf_le_right) lim
/-- 线性组合核对Tendsto条件 -/
theorem tendstoGtStep13 (S:L) (x:L2F L):Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := tendstoGtTop7 (a := fun a:ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim':Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low:Tendsto (fun a => val S-(val (⊤ : L)-val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => strictMonotoneLe inf_le_left
  have := subLeAdd S (le_top:x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith
/-- 选取μ满足IsFiniteMeasure -/
theorem isFinEqStep (x:L2F L) {S T:L} (h:T ≤ S): ∃ μ:Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a)-val (T ⊓ x.step a) := by
  refine isFinMes (M := totalRank L) (fun a b hab => ?_)
    (fun a => (contGtStep S x a).sub (contGtStep T x a))
    (by simpa using (tendstoGtStep14 S x).sub (tendstoGtStep14 T x)) fun a => ?_
  · have mod := val_sup_add_val_inf (S ⊓ x.step b) (T ⊓ x.step a)
    have meet:S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join:val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      strictMonotoneLe (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [leTopNonnegLe (S ⊓ x.step a), padicNonneg (T ⊓ x.step a)]
/-- 选取满足条件的slice -/
def slice (x:L2F L) (S:L):Measure ℝ := (isFinEqStep x (bot_le: ⊥ ≤ S)).choose
/-- 验证slice x S测度有限 -/
instance (x:L2F L) (S:L):IsFiniteMeasure (slice x S) := (isFinEqStep x (bot_le: ⊥ ≤ S)).choose_spec.1
/-- 把real化为val -/
theorem sliceEqStep (x:L2F L) (S:L) (a:ℝ):(slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (isFinEqStep x (bot_le: ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]
/-- 改写得slice x T≤slice x S -/
theorem sliceBd (x:L2F L) {S T:L} (h:T ≤ S):slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := isFinEqStep x h
  have:slice x S = slice x T+ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, sliceEqStep, sliceEqStep, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl
/-- 把slice化为实数嵌入 -/
theorem sliceEqReal (x:L2F L) (S:L):slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), sliceEqStep] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (tendstoGtStep13 S x))
/-- 选取ν满足IsFiniteMeasure -/
theorem univEqReal (x y:L2F L): ∃ ν:Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := iciBd (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => sliceBd x le_top) (fun b c h => sliceBd x (y.anti h))
    (fun t ht => by
      simp only [sliceEqReal] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (tendstoGtStep13 ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [sliceEqReal] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (tendstoGtStep14 ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read: ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [sliceEqStep, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((contGtStep (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le
end APF.IntgMes
end
end

/- P.M49636 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
/-- 选取ν满足IsFiniteMeasure -/
theorem exjointMes (x y:L2F L): ∃ ν:Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := IntgMes.univEqReal x y
/-- 选取满足条件的rankMeas -/
def rankMeas (x y:L2F L):Measure (ℝ × ℝ) := (exjointMes x y).choose
/-- 用映射定义rankMes -/
def rankMes (x:L2F L):Measure ℝ := (rankMeas x x).map Prod.fst
/-- 用积分定义mom1 -/
def mom1 (x:L2F L):ℝ := ∫ a, a ∂x.rankMes
/-- 用和定义integratedDeg -/
def integratedDeg (deg:L → ℝ) (x:L2F L):ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a)-deg ⊤)
end L2F
/-- 取negShift为y.shift (-y.mom1) -/
def L2F.negShift {L:Type*} [CRL L] (y:L2F L):L2F L := y.shift (-y.mom1)
end APF
end
end

/- P.M81603 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
variable {L:Type*} [CRL L]
/-- 比较val在a和b处 -/
theorem strictMonotoneLe {a b:L} (h:a ≤ b):val a ≤ val b := RLat.strict.monotone h
/-- 子模系中有0≤val a -/
theorem padicNonneg (a:L):0 ≤ val a := CRL.val_bot (L := L) ▸ strictMonotoneLe bot_le
/-- 推出val a≤totalRank L -/
theorem leTopNonnegLe (a:L):val a ≤ totalRank L := strictMonotoneLe le_top
/-- 验证rankMeas测度有限 -/
instance (x y:L2F L):IsFiniteMeasure (rankMeas x y) := (exjointMes x y).choose_spec.1
/-- 验证x.rankMes测度有限 -/
instance (x:L2F L):IsFiniteMeasure x.rankMes := by unfold rankMes; infer_instance
/-- 把real化为val -/
theorem jointIci (x y:L2F L) (a b:ℝ):(rankMeas x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exjointMes x y).choose_spec.2 a b
/-- 由leTopNonnegLe推得tendstoGtStep4 -/
theorem tendstoGtStep4 (y:L2F L):Tendsto (fun n:ℕ => val (y.step (-n))) atTop (𝓝 (totalRank L)) := by
  have mono:Monotone fun n:ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := RLat.up _ mono ⟨totalRank L, by rintro _ ⟨n, rfl⟩; exact leTopNonnegLe _⟩
  have top:b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim
/-- 线性组合核对Tendsto条件 -/
theorem tendstoGtStep11 (S:L) (y:L2F L) :
    Tendsto (fun n:ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low:Tendsto (fun n:ℕ => val S+val (y.step (-n))-totalRank L) atTop (𝓝 (val S)) := by
    simpa using ((tendstoGtStep4 y).const_add (val S)).sub_const (totalRank L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => strictMonotoneLe inf_le_left
  have := RLat.val_sup_add_val_inf S (y.step (-n))
  have := leTopNonnegLe (S ⊔ y.step (-n))
  dsimp only
  linarith
/-- 化简证线性组合得μ=ν -/
theorem genSpaceEq {μ ν:Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h: ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)):μ = ν := by
  have gen:MeasurableSpace.generateFrom (range (Ici:ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover: ⋃ n:ℕ, Ici (-n:ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span:IsCountablySpanning (range (Ici:ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n:ℝ) ×ˢ Ici (-n:ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)
/-- 改写得rankMeas x y=μ -/
theorem mesE (x y:L2F L) {μ:Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h: ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)):rankMeas x y = μ :=
  genSpaceEq fun a b => by rw [jointIci, h]
/-- 把rankMeas化为映射 -/
theorem mesId8 (x y:L2F L):rankMeas y x = (rankMeas x y).map Prod.swap :=
  mesE _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointIci, inf_comm]
/-- 验证tendstoGtReal7 -/
private theorem tendstoGtReal7 {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {s:ℕ → Set α} (hs:Monotone s):Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)
/-- 线性组合，把并集化为univ -/
private theorem iciEqUniv: ⋃ n:ℕ, Ici (-n:ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
/-- 子模系中函数单调 -/
private theorem monotoneGtIci:Monotone fun n:ℕ => Ici (-n:ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))
/-- 把real化为val -/
theorem mesEqStep2 (x y:L2F L) (a:ℝ):(rankMeas x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendstoGtReal7 (rankMeas x y) (s := fun n:ℕ => Ici a ×ˢ Ici (-n:ℝ))
    fun _ _ h => prod_mono le_rfl (monotoneGtIci h)
  rw [← prod_iUnion, iciEqUniv] at lim
  simp only [jointIci] at lim
  exact tendsto_nhds_unique lim (tendstoGtStep11 _ y)
/-- 把real化为val -/
theorem mesEqStep3 (x y:L2F L) (b:ℝ):(rankMeas x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [mesId8 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, mesEqStep2]
/-- 把real化为val -/
private theorem mesEqStep4 (x y:L2F L) (a:ℝ):((rankMeas x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, mesEqStep2]
/-- 将real值化为val (x.step a) -/
theorem rankstep (x:L2F L) (a:ℝ):x.rankMes.real (Ici a) = val (x.step a) := mesEqStep4 x x a
/-- 推出x.rankMes.real univ=totalRank L -/
theorem rankuniv (x:L2F L):x.rankMes.real univ = totalRank L := by
  have lim := tendstoGtReal7 x.rankMes monotoneGtIci
  rw [iciEqUniv] at lim
  simp only [rankstep] at lim
  exact tendsto_nhds_unique lim (tendstoGtStep4 x)
/-- 改写得x.rankMes=μ -/
theorem mesIciEq (x:L2F L) {μ:Measure ℝ} [IsFiniteMeasure μ] (h: ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.rankMes = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [rankstep, h])
/-- 把映射化为x.rankMes -/
theorem mapMes (x y:L2F L):(rankMeas x y).map Prod.fst = x.rankMes := (mesIciEq x (mesEqStep4 x y)).symm
/-- 把映射化为y.rankMes -/
theorem mapsndMes (x y:L2F L):(rankMeas x y).map Prod.snd = y.rankMes := by
  rw [mesId8 y x, Measure.map_map measurable_snd measurable_swap]
  exact mapMes y x
/-- 把real化为totalRank L -/
theorem mesId5 (x y:L2F L):(rankMeas x y).real univ = totalRank L := by
  rw [← rankuniv x, ← mapMes x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]
/-- 将x.rankMes.real化为差 -/
theorem realEqStep2 (x:L2F L) (a:ℝ):x.rankMes.real (Iio a) = totalRank L-val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, rankuniv, rankstep]
/-- 用∞控制幂的积分 -/
private theorem ioiBd {μ:Measure ℝ} [IsFiniteMeasure μ] {s:ℝ → Set ℝ} {g:ℝ → ℝ}
    (hg:IntegrableOn g (Ioi 0)) (h: ∀ t > 0, g t = t*μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t)*ENNReal.ofReal (t^((2:ℝ)-1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
/-- 化简得MemLp f 2 μ -/
private theorem memLp7 {μ:Measure ℝ} {f:ℝ → ℝ} (hf:Measurable f)
    (h: ∫⁻ a, ENNReal.ofReal (f a^(2:ℝ)) ∂μ < ∞):MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h
/-- 用comp_neg_Ioi推出MemLp -/
theorem memLpA (x:L2F L):MemLp (fun a:ℝ => a) 2 x.rankMes := by
  have m₁:Measurable fun a:ℝ => max a 0 := by fun_prop
  have m₂:Measurable fun a:ℝ => max (-a) 0 := by fun_prop
  have pos:MemLp (fun a:ℝ => max a 0) 2 x.rankMes := by
    refine memLp7 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiBd x.integrableOn_Ioi_mul_val fun t ht => ?_)
    rw [← rankstep]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg:MemLp (fun a:ℝ => max (-a) 0) 2 x.rankMes := by
    refine memLp7 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int:IntegrableOn (fun t => -t*(totalRank L-val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrableOn_Iio_mul_sub_val
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiBd int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← realEqStep2, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]
/-- 用comp_of_map推出MemLp -/
theorem memGtMes (x y:L2F L):MemLp (fun p:ℝ × ℝ => p.1) 2 (rankMeas x y) := by
  have := memLpA x
  rw [← mapMes x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable
/-- 用comp_of_map推出MemLp -/
theorem memGtMes2 (x y:L2F L):MemLp (fun p:ℝ × ℝ => p.2) 2 (rankMeas x y) := by
  have := memLpA y
  rw [← mapsndMes x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable
end L2F
end APF
end
end

/- P.M02502 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {L:Type*} [CRL L]
section Limits
variable {Ω ι:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop:Filter ι).IsCountablyGenerated] {s:ι → Set Ω} {u:ι → L}
/-- 把μ.real化为上确界 -/
theorem real5 (hs:Monotone s) (hu:Monotone u) (h: ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CRL.tendstoGtTop7 hu)
/-- 把μ.real化为下确界 -/
theorem real12 (hm: ∀ i, MeasurableSet (s i)) (hs:Antitone s) (hu:Antitone u)
    (h: ∀ i, μ.real (s i) = val (u i)):μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CRL.tendstoGtTop6 hu)
end Limits
/-- 用交定义distBd4 -/
def distBd4 (x y:L2F L) (p:ℝ × ℝ):L := x.step p.1 ⊓ y.step p.2
variable (x y:L2F L)
/-- 子模系中distBd4 x y反单调 -/
theorem antitoneDistBd:Antitone (distBd4 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)
/-- 把real化为val -/
theorem realEqBd (p:ℝ × ℝ):(rankMeas x y).real (Ici p) = val (distBd4 x y p) := by
  rw [distBd4, ← jointIci, Ici_prod_Ici]
/-- 把交化为上确界 -/
theorem distEqSup {ι:Type*} (p:ℝ × ℝ) (s:Finset ι) (f:ι → ℝ × ℝ) :
    distBd4 x y p ⊓ s.sup (fun i => distBd4 x y (f i)) = s.sup fun i => distBd4 x y (p ⊔ f i) := by
  classical
  have h := sup5 x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h
/-- 对s归纳，把real化为val -/
theorem realEqSup {ι:Type*} (s:Finset ι) (f:ι → ℝ × ℝ) :
    (rankMeas x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => distBd4 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CRL.val_bot]
  | insert j s _ ih =>
    have measGt := measureReal_union_add_inter (μ := rankMeas x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have cNePow := RLat.val_sup_add_val_inf (distBd4 x y (f j)) (s.sup fun i => distBd4 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at measGt
    rw [distEqSup] at cNePow
    rw [ih, ih, realEqBd] at measGt
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith
/-- 把real化为上确界 -/
theorem realEqBd2 {ι:Type*} [Countable ι] (f:ι → ℝ × ℝ) :
    (rankMeas x y).real (⋃ i, Ici (f i)) = val (⨆ i, distBd4 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine real5 (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [realEqSup, Finset.sup_eq_iSup]
/-- 线性组合，把real化为上确界 -/
theorem realEqBd3 {ι κ:Type*} [Countable ι] [Countable κ] (f:ι → ℝ × ℝ) (g:κ → ℝ × ℝ) :
    (rankMeas x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, distBd4 x y (f i)) ⊓ ⨆ k, distBd4 x y (g k)) := by
  have measGt := measureReal_union_add_inter (μ := rankMeas x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have cNePow := RLat.val_sup_add_val_inf (⨆ i, distBd4 x y (f i)) (⨆ k, distBd4 x y (g k))
  have both := realEqBd2 x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, realEqBd2, realEqBd2] at measGt
  linarith
/-- 把上确界化为x.step a -/
theorem distBdEqStep (a:ℝ): ⨆ n:ℕ, distBd4 x y (a, -n) = x.step a := by
  have mono:Monotone fun n:ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top: ⨆ n:ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [distBd4]
  rw [← CRL.infLeInfLeftBdEq mono.directed_le, top, inf_top_eq]
/-- 把并集化为条件集 -/
theorem ici7 (a:ℝ): ⋃ n:ℕ, Ici (a, (-n:ℝ)) = {p:ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩
/-- 取满足c<q.1+q.2的子型 -/
def HermiteH (c:ℝ):Type := {q:ℚ × ℚ // c < q.1+q.2}
/-- 为HermiteH c给出Countable -/
instance (c:ℝ):Countable (HermiteH c) := Subtype.countable
/-- 由q.1.1构造mvPEqEval -/
def HermiteH.mvPEqEval {c:ℝ} (q:HermiteH c):ℝ × ℝ := (q.1.1, q.1.2)
/-- 选取q使q.mvPEqEval≤p -/
theorem valLtOne12 {c:ℝ} {p:ℝ × ℝ} (h:c < p.1+p.2): ∃ q:HermiteH c, q.mvPEqEval ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c-q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩
/-- 把并集化为条件集 -/
theorem iciEqAdd (c:ℝ): ⋃ q:HermiteH c, Ici q.mvPEqEval = {p:ℝ × ℝ | c < p.1+p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), valLtOne12⟩
/-- 用上确界定义mulReal -/
def mulReal (c:ℝ):L := ⨆ q:HermiteH c, distBd4 x y q.mvPEqEval
/-- 推出distBd4 x y p≤mulReal x y c -/
theorem distBdBd4 {c:ℝ} {p:ℝ × ℝ} (h:c < p.1+p.2):distBd4 x y p ≤ mulReal x y c :=
  (valLtOne12 h).elim fun q hq => le_iSup_of_le q (antitoneDistBd x y hq)
/-- 子模系中mulReal x y反单调 -/
theorem antitone15:Antitone (mulReal x y) := fun _ _ h => iSup_le fun q => distBdBd4 x y (h.trans_lt q.2)
/-- 把real化为val -/
theorem realEqStep5 (a c:ℝ) :
    (rankMeas x y).real ({p | a ≤ p.1} ∩ {p | c < p.1+p.2}) = val (x.step a ⊓ mulReal x y c) := by
  rw [← ici7, ← iciEqAdd, realEqBd3, distBdEqStep, mulReal]
/-- 把阶梯值化为下确界 -/
theorem stepEqIio4 (c:ℝ):(convolution x y).step c = ⨅ c':Iio c, mulReal x y c' := by
  rw [stepEqIio2, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => distBdBd4 x y (p := (a, d-a)) (by simpa using l))
  · exact le_iSup_of_le q.mvPEqEval.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))
/-- 把rankMeas化为映射 -/
theorem evalIffEqMes:rankMeas x (convolution x y) = (rankMeas x y).map fun p => (p.1, p.1+p.2) :=
  mesE _ _ fun a c => by
    have:Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), stepEqIio4, inf_iInf,
      ← real12 (s := fun c':Iio c => {p:ℝ × ℝ | a ≤ p.1} ∩ {p:ℝ × ℝ | c' < p.1+p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (antitone15 x y (Subtype.coe_le_coe.2 l))) fun c' => realEqStep5 x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩
/-- 按定义，把rankMes化为和 -/
theorem add60:(convolution x y).rankMes = (rankMeas x y).map fun p => p.1+p.2 := by
  rw [← mapsndMes x (convolution x y), evalIffEqMes, Measure.map_map measurable_snd (by fun_prop)]
  rfl
end APF.L2F.IsUpperSnd
end
end

/- P.M60512 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.IntgMes
open RLat L2F
variable {L:Type*} [CRL L]
/-- 把rankMeas化为实数嵌入 -/
theorem mesEqReal (x y:L2F L) (a b:ℝ) :
    rankMeas x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := rankMeas x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, mesEqStep2, jointIci] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]
/-- 子模系中函数可测 -/
theorem msGtRel (x y:L2F L) (r:ℝ):Measurable fun a => rel (x.step a) (y.step (a-r)) := by
  have m₁:Antitone fun a => val (x.step a) := fun a b h => RLat.strictMonotoneLe (x.anti h)
  have m₂:Antitone fun a => val (x.step a ⊓ y.step (a-r)) := fun a b h =>
    RLat.strictMonotoneLe (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable
/-- 由mesEqReal推得eNNRealId7 -/
theorem eNNRealId7 (x y:L2F L) (r:ℝ): ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a-r))) =
    ∫⁻ p, ENNReal.ofReal (p.1-p.2-r) ∂rankMeas x y := by
  have hs:MeasurableSet {q:ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1-r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := rankMeas x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← mesEqReal]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1-p.2-r = p.1-(p.2+r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]
/-- 验证子模系的MemLp -/
theorem memGtMes3 (x y:L2F L):MemLp (fun p:ℝ × ℝ => p.1-p.2) 2 (rankMeas x y) :=
  (memGtMes x y).sub (memGtMes2 x y)
/-- 子模系中max可积 -/
theorem intgGtMax2 (x y:L2F L) (r:ℝ):Integrable (fun p:ℝ × ℝ => max (p.1-p.2-r) 0) (rankMeas x y) :=
  (((memGtMes3 x y).integrable one_le_two).sub (integrable_const r)).pos_part
/-- 将实数嵌入展开为积分 -/
theorem eNNRealId10 (x y:L2F L) (r:ℝ):ENNReal.ofReal (∫ p, max (p.1-p.2-r) 0 ∂rankMeas x y) =
    ∫⁻ p, ENNReal.ofReal (p.1-p.2-r) ∂rankMeas x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (intgGtMax2 x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]
/-- 改写证函数可积 -/
theorem intgGtRel (x y:L2F L) (r:ℝ):Integrable fun a => rel (x.step a) (y.step (a-r)) := by
  refine ⟨(msGtRel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => relNonneg _ _), eNNRealId7, ← eNNRealId10]
  exact ENNReal.ofReal_lt_top
/-- 推出0≤integratedRank x y r -/
theorem valNonneg34 (x y:L2F L) (r:ℝ):0 ≤ integratedRank x y r := integral_nonneg fun _ => relNonneg _ _
/-- 将实数嵌入展开为积分 -/
theorem eNNRealId3 (x y:L2F L) (r:ℝ) :
    ENNReal.ofReal (integratedRank x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a-r))) :=
  ofReal_integral_eq_lintegral_ofReal (intgGtRel x y r) (.of_forall fun _ => relNonneg _ _)
/-- 将integratedRank展开为积分 -/
theorem max2 (x y:L2F L) (r:ℝ):integratedRank x y r = ∫ p, max (p.1-p.2-r) 0 ∂rankMeas x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (valNonneg34 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [eNNRealId3, eNNRealId7]
  exact (eNNRealId10 x y r).symm
/-- integratedRank反单调 -/
theorem antitone3 (x y:L2F L):Antitone (integratedRank x y) := fun r r' h =>
  integral_mono (intgGtRel x y r') (intgGtRel x y r) fun a =>
    relBd _ (y.anti (sub_le_sub_left h a))
/-- 把积分化为实数嵌入 -/
theorem ioiEqReal4 (u:ℝ): ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u-r) = ENNReal.ofReal (max u 0^2/2) := by
  have cut: ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u-r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u-r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring
/-- 子模系中max可积 -/
theorem intgGtMax3 (x y:L2F L) :
    Integrable (fun p:ℝ × ℝ => max (p.1-p.2) 0^2/2) (rankMeas x y) :=
  (memGtMes3 x y).pos_part.integrable_sq.div_const 2
/-- 把积分化为实数嵌入 -/
theorem ioiEqReal5 (x y:L2F L): ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRank x y r) =
    ENNReal.ofReal (∫ p, max (p.1-p.2) 0^2/2 ∂rankMeas x y) := by
  simp only [eNNRealId3, eNNRealId7]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (intgGtMax3 x y) (.of_forall fun p => by positivity)]
  simp only [ioiEqReal4]
/-- 由ofReal_lt_top推得intOnIoi -/
theorem intOnIoi (x y:L2F L):IntegrableOn (integratedRank x y) (Ioi 0) := by
  refine ⟨(antitone3 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (valNonneg34 x y)), ioiEqReal5]
  exact ENNReal.ofReal_lt_top
/-- 把积分化为幂的积分 -/
theorem ioiEqMax2 (x y:L2F L) :
    ∫ r in Ioi (0:ℝ), integratedRank x y r = ∫ p, max (p.1-p.2) 0^2/2 ∂rankMeas x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (valNonneg34 x y)) (integral_nonneg fun p => by positivity),
    ← ioiEqReal5, ofReal_integral_eq_lintegral_ofReal (intOnIoi x y) (.of_forall (valNonneg34 x y))]
/-- 以积分表示距离平方 -/
theorem powEqIoi (x y:L2F L) :
    l2Dist x y^2 = 2*((∫ r in Ioi (0:ℝ), integratedRank x y r) + ∫ r in Ioi (0:ℝ), integratedRank y x r) := by
  rw [l2Dist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (valNonneg34 _ _ _) (valNonneg34 _ _ _))),
    integral_add (intOnIoi x y) (intOnIoi y x)]
/-- 以积分表示距离平方 -/
theorem powEqMes (x y:L2F L):l2Dist x y^2 = ∫ p, (p.1-p.2)^2 ∂rankMeas x y := by
  have int := intgGtMax3 y x
  rw [mesId8 x y] at int
  have isIntIff:Integrable (fun p:ℝ × ℝ => max (p.2-p.1) 0^2/2) (rankMeas x y) := int.comp_measurable measurable_swap
  rw [powEqIoi, ioiEqMax2, ioiEqMax2, mesId8 x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (intgGtMax3 x y) isIntIff, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
end APF.IntgMes
end
end

/- P.M95757 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.IntgMes
open RLat L2F
variable {L:Type*} [CRL L]
/-- 子模系中有0≤l2Dist x y -/
theorem ioiNonneg (x y:L2F L):0 ≤ l2Dist x y := Real.sqrt_nonneg _
/-- 化简得integratedRank x y r=0 -/
theorem supIff3 {x y:L2F L} {r:ℝ} (h: ∀ a, x.step a ≤ y.step (a-r)):integratedRank x y r = 0 := by
  simp only [integratedRank, fun a => relEqZero (h a), integral_zero]
/-- 化简得l2Dist x x=0 -/
theorem valEqZero312 (x:L2F L):l2Dist x x = 0 := by
  have zero: ∫ r in Ioi (0:ℝ), integratedRank x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    supIff3 fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using powEqIoi x x
/-- 用和控制integratedRank -/
theorem addBd146 (x y z:L2F L) (r r':ℝ):integratedRank x z (r+r') ≤ integratedRank x y r+integratedRank y z r' := by
  have shift:integratedRank y z r' = ∫ a, rel (y.step (a-r)) (z.step (a-r-r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a-r'))) r).symm
  have int:Integrable fun a => rel (y.step (a-r)) (z.step (a-r-r')) :=
    (intgGtRel y z r').comp_sub_right r
  rw [shift, integratedRank, integratedRank, ← integral_add (intgGtRel x y r) int]
  refine integral_mono (intgGtRel x z _) ((intgGtRel x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact relBd2 _ _ _
/-- 由intOnIoi推得ioiBd3 -/
theorem ioiBd3 (x y z:L2F L) {s t:ℝ} (hs:0 < s) (ht:0 < t) (h:s+t = 1) :
    ∫ r in Ioi (0:ℝ), integratedRank x z r ≤ s⁻¹*(∫ r in Ioi (0:ℝ), integratedRank x y r)+t⁻¹ * ∫ r in Ioi (0:ℝ), integratedRank y z r := by
  have int: ∀ (x y:L2F L) {s:ℝ}, 0 < s → IntegrableOn (fun r => integratedRank x y (s*r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (integratedRank x y) 0 hs).2 (by simpa using intOnIoi x y)
  have scale: ∀ (x y:L2F L) {s:ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), integratedRank x y r = ∫ r in Ioi (0:ℝ), integratedRank x y (s*r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (integratedRank x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (intOnIoi x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := addBd146 x y z (s*r) (t*r)
  rwa [← add_mul, h, one_mul] at this
/-- 用和控制幂 -/
theorem ioiBd8 (x y z:L2F L) {s t:ℝ} (hs:0 < s) (ht:0 < t) (h:s+t = 1) :
    l2Dist x z^2 ≤ s⁻¹*l2Dist x y^2+t⁻¹*l2Dist y z^2 := by
  have h₁ := ioiBd3 x y z hs ht h
  have h₂ := ioiBd3 z y x ht hs (by linarith)
  simp only [powEqIoi]
  linarith
/-- 清分母时用和控制l2Dist x z -/
theorem addBd142 (x y z:L2F L):l2Dist x z ≤ l2Dist x y+l2Dist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩: ∃ a, a = l2Dist x y+ε/2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩: ∃ b, b = l2Dist y z+ε/2 := ⟨_, rfl⟩
  have a₀:0 < a := by linarith [ioiNonneg x y]
  have b₀:0 < b := by linarith [ioiNonneg y z]
  have le:l2Dist x z^2 ≤ (a+b)^2 :=
    calc l2Dist x z^2 ≤ (a/(a+b))⁻¹*l2Dist x y^2+(b/(a+b))⁻¹*l2Dist y z^2 :=
          ioiBd8 x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a/(a+b))⁻¹*a^2+(b/(a+b))⁻¹*b^2 := by
          gcongr <;> first | exact ioiNonneg _ _ | linarith
      _ = (a+b)^2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]
/-- 化简证函数可测 -/
theorem msGtStep2 (x y:L2F L):Measurable fun a => rkDist (x.step a) (y.step a) := by
  simpa only [rel2, sub_zero] using (msGtRel x y 0).fun_add (msGtRel y x 0)
/-- 由sub_zero推得eNNRealId11 -/
theorem eNNRealId11 (x y:L2F L) :
    ∫⁻ a, ENNReal.ofReal (rkDist (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1-p.2| ∂rankMeas x y := by
  have h₁ := eNNRealId7 x y 0
  have h₂ := eNNRealId7 y x 0
  have m₁ := msGtRel x y 0
  rw [mesId8 x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [rel2, fun a b => ENNReal.ofReal_add (relNonneg (L := L) a b) (relNonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]
/-- 化简证函数可积 -/
theorem intgGtStep9 (x y:L2F L):Integrable fun a => rkDist (x.step a) (y.step a) := by
  have int:Integrable fun a => rel (x.step a) (y.step (a-0))+rel (y.step a) (x.step (a-0)) :=
    (intgGtRel x y 0).add (intgGtRel y x 0)
  simpa only [rel2, sub_zero] using int
/-- 改写证明stepEqMes -/
theorem stepEqMes (x y:L2F L): ∫ a, rkDist (x.step a) (y.step a) = ∫ p, |p.1-p.2| ∂rankMeas x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valNonneg8 _ _) (intgGtStep9 x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), eNNRealId11]
/-- 用积控制幂 -/
theorem intLeReal3 {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ] {f:Ω → ℝ}
    (hf:MemLp f 2 μ):(∫ ω, f ω ∂μ)^2 ≤ μ.real univ * ∫ ω, f ω^2 ∂μ := by
  have int := hf.integrable one_le_two
  have distBd4: ∀ t:ℝ, 0 ≤ μ.real univ*(t*t)+(-2 * ∫ ω, f ω ∂μ)*t + ∫ ω, f ω^2 ∂μ := fun t => by
    have expand: ∫ ω, (t*t+(-2*t)*f ω+f ω^2) ∂μ =
        μ.real univ*(t*t)+(-2*t)*(∫ ω, f ω ∂μ) + ∫ ω, f ω^2 ∂μ := by
      have lin:Integrable (fun ω => t*t+(-2*t)*f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg:0 ≤ ∫ ω, (t*t+(-2*t)*f ω+f ω^2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t-f ω)]
    linarith
  have := discrim_le_zero distBd4
  rw [discrim] at this
  linarith
/-- 用积控制积分 -/
theorem integrableLeDist (x y:L2F L): ∫ a, rkDist (x.step a) (y.step a) ≤ √(totalRank L)*l2Dist x y := by
  have cs := intLeReal3 (show MemLp (fun p:ℝ × ℝ => |p.1-p.2|) 2 (rankMeas x y) from (memGtMes3 x y).abs)
  simp only [sq_abs, ← powEqMes, mesId5] at cs
  rw [stepEqMes]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (ioiNonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CRL.ordNonneg]
/-- 化简证双向比较得x=y -/
theorem xEqY36 {x y:L2F L} (h:l2Dist x y = 0):x = y := by
  have zero: ∫ a, rkDist (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrableLeDist x y) (integral_nonneg fun a => valNonneg8 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => valNonneg8 _ _) (intgGtStep9 x y)] at zero
  exact xEqY3 (Measure.dense_of_ae zero) fun a ha => aEqB5 ha
end APF.IntgMes
end
end

/- P.M48127 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {L:Type*} [CRL L]
/-- 把μ.real化为上确界 -/
theorem realEqStep4 {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ] (z:L2F L) (w:L)
    {s:ℝ → Set Ω} (hs:Antitone s) (h: ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U:Set ℝ}
    (hU:U.OrdConnected):μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [CRL.val_bot]
  have:Nonempty U := ne.to_subtype
  have anti:Antitone fun a:U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', CRL.infLeInfLeftBdEq anti.directed_le]
  exact real5 (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _
/-- 双向比较得⋃ a∈U,Ici a=U -/
theorem iciEqU {U:Set ℝ} (hU:IsUpperSet U): ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici
/-- 把real化为上确界 -/
theorem mesEqStep5 (x y:L2F L) {U V:Set ℝ} (hU:IsUpperSet U) (hV:IsUpperSet V) :
    (rankMeas x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first: ∀ b, (rankMeas x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← realEqStep4 (μ := rankMeas x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [jointIci, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, iciEqU hU]
  rw [← realEqStep4 y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, iciEqU hV]
/-- 把rankMeas化为映射 -/
theorem mes10 (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (x y:L2F L) :
    rankMeas (comp φ hφ x) (comp ψ hψ y) = (rankMeas x y).map fun p => (φ p.1, ψ p.2) :=
  mesE _ _ fun a b => by
    have measGt:Measurable fun p:ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply measGt (measurableSet_Ici.prod measurableSet_Ici), compstep, compstep,
      ← mesEqStep5 x y (U := {z | a ≤ φ z}) (V := {z | b ≤ ψ z}) (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl
/-- 按定义，把rankMeas化为映射 -/
theorem mesId12 (x:L2F L):rankMeas x x = x.rankMes.map fun a => (a, a) :=
  mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← rankstep,
      ← Ici_inter_Ici]
    rfl
/-- 推出⨆ b∈Ici a,x.step b=x.step a -/
theorem iciEqStep2 (x:L2F L) (a:ℝ): ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)
/-- 构造PrimesPmin所需见证 -/
theorem mulGt9 (t:ℝ≥0):PrimesPmin fun a => (t:ℝ)*a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  rankLePow := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩
/-- 逐点，把dilate t x化为comp -/
theorem evalIffEqMulGt (t:ℝ≥0) (x:L2F L):dilate t x = comp _ (mulGt9 t) x := by
  apply APF.L2F.ext; funext a
  rw [compstep]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zEqCone, ite_eq_left rfl, constEqBot]
    split_ifs with h <;> simp [h, x.top]
  · have pos:(0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [evalIffEqStep ht, ← iciEqStep2]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]
/-- 把rankMeas化为映射 -/
theorem mes13 (s t:ℝ≥0) (x y:L2F L) :
    rankMeas (dilate s x) (dilate t y) = (rankMeas x y).map fun p => ((s:ℝ)*p.1, (t:ℝ)*p.2) := by
  rw [evalIffEqMulGt, evalIffEqMulGt, mes10]
/-- 化简得PrimesPmin id -/
theorem monotoneE:PrimesPmin id := ⟨monotone_id, 1, fun a => by simp⟩
/-- 逐点得comp id monotoneE x=x -/
theorem monotoneEqX (x:L2F L):comp id monotoneE x = x := L2F.ext (funext fun a => iciEqStep2 x a)
/-- 分类得PrimesPmin (U.indicator 1) -/
theorem indicatorA4 {U:Set ℝ} (hU:IsUpperSet U):PrimesPmin (U.indicator 1) where
  mono a b h := by
    by_cases ha:a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  rankLePow := ⟨1, fun a => by
    by_cases h:a ∈ U <;> simp [h, add_nonneg]⟩
/-- 逐点，把上确界化为comp -/
theorem stepEqIndicator (x:L2F L) {U:Set ℝ} (hU:IsUpperSet U) :
    ofLatEl (⨆ b ∈ U, x.step b) = comp _ (indicatorA4 hU) x := by
  apply APF.L2F.ext; funext a
  rw [compstep]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all: ∀ b, a ≤ U.indicator (1:ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [stepEqTop _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some: ∀ b, a ≤ U.indicator (1:ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h:b ∈ U <;> simp [h, h₁, h₀]
    simp only [stepEqS _ h₀ h₁, mem_ofPred_eq, some]
  · have none: ∀ b, ¬ a ≤ U.indicator (1:ℝ → ℝ) b := fun b => by
      by_cases h:b ∈ U <;> simp [h, h₁, h₀]
    simp [stepEqBot3 _ h₁, none]
end APF.L2F.IsUpperSnd
end
end

/- P.M02727 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.IntgMes
open RLat L2F
variable {L:Type*} [CRL L]
/-- 用C控制积分 -/
theorem eNNRealLeC {μ:Measure ℝ} {f:ℕ → ℝ → ℝ} {g:ℝ → ℝ} {C:ℝ≥0∞} (hf: ∀ n, Measurable (f n))
    (lim: ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (valLePow: ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C): ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' valLePow.frequently
/-- 用实数嵌入控制积分 -/
theorem eNNRealBd27 (x y:L2F L) :
    ∫⁻ a, ENNReal.ofReal (rkDist (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalRank L)*l2Dist x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (intgGtStep9 x y) (.of_forall fun a => valNonneg8 _ _)]
  exact ENNReal.ofReal_le_ofReal (integrableLeDist x y)
/-- 逐项比较证函数可求和 -/
theorem summGtStep2 {x y:ℕ → L2F L} (h:Summable fun n => l2Dist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => rkDist ((x n).step a) ((y n).step a) := by
  have measGt: ∀ n, Measurable fun a => ENNReal.ofReal (rkDist ((x n).step a) ((y n).step a)) := fun n =>
    (msGtStep2 _ _).ennreal_ofReal
  have fin: ∫⁻ a, ∑' n, ENNReal.ofReal (rkDist ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measGt n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n => eNNRealBd27 (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (ioiNonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum measGt) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (valNonneg8 _ _)] using ENNReal.summable_toReal ha.ne
/-- 选取函数k满足StrictMono -/
theorem strictGtStep {x:ℕ → L2F L} {y:L2F L} (h:Tendsto (fun n => l2Dist (x n) y) atTop (𝓝 0)) :
    ∃ k:ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => rkDist ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n:ℕ => h.eventually_lt_const (show (0:ℝ) < (1/2)^n by positivity)
  have sum:Summable fun n => l2Dist (x (k n)) y :=
    .of_nonneg_of_le (fun n => ioiNonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (summGtStep2 (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩
/-- 选取b满足Tendsto -/
theorem tendstoGtTop62 {s:ℕ → L} (h:Summable fun n => rkDist (s n) (s (n+1))) :
    ∃ b, Tendsto (fun n => rkDist (s n) b) atTop (𝓝 0) := by
  let := RLat.metSpace (L := L)
  have rangeBd2:CauchySeq s := cauchySeq_of_summable_dist h
  exact exLimSig s (Metric.cauchySeq_iff.1 rangeBd2)
/-- 选取函数y满足Antitone -/
theorem antitoneEqIio {u:ℕ → L2F L} (h: ∀ᵐ a, ∃ s, Tendsto (fun n => rkDist ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y:ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => rkDist ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => rkDist ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha:a ∈ D) => ha
  let y:ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti:Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below: ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above: ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    xLeY2 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have hAntitoneEqAnti:Antitone fun a => val (y a) := fun a b h => RLat.strictMonotoneLe (anti h)
    filter_upwards [h, hAntitoneEqAnti.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim:Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont:ContinuousAt _ a).continuousWithinAt.tendsto
    have le:val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using RLat.strictMonotoneLe (below a ha b hb)
    exact aEqB3 (above a ha) le ▸ hs a ha
/-- 用实数嵌入控制积分 -/
theorem ioiLeReal3 (x:L2F L): ∫⁻ t in Ioi (0:ℝ), x.rankMes {s | t ≤ |s|}*ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s^2 ∂x.rankMes) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.rankMes (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (memLpA x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]
/-- 用实数嵌入控制积分 -/
theorem ioiLeReal (x:L2F L): ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t*val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s^2 ∂x.rankMes) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (ioiLeReal3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← rankstep, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _
/-- 用实数嵌入控制积分 -/
theorem ioiLeReal2 (x:L2F L): ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t*(totalRank L-val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s^2 ∂x.rankMes) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (ioiLeReal3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← realEqStep2, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _
/-- 验证tendstoGtTop8 -/
theorem tendstoGtTop8 {s:ℕ → L} {b:L} (h:Tendsto (fun n => rkDist (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h)
/-- 由单调性得c=0 -/
theorem cEqZero17 {g:ℝ → ℝ} {c:ℝ} (int:IntegrableOn (fun t => t*g t) (Ioi 0)) (hc:0 ≤ c)
    (h: ∀ t, c ≤ g t):c = 0 := by
  have:IntegrableOn (fun _:ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this
/-- 由单调性得IsL2Fil y -/
theorem antitoneMs {u:ℕ → L2F L} {y:ℝ → L} {B:ℝ} (anti:Antitone y) (left: ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim: ∀ᵐ a, Tendsto (fun n => rkDist ((u n).step a) (y a)) atTop (𝓝 0)) (valLePow: ∀ n, ∫ s, s^2 ∂(u n).rankMes ≤ B) :
    IsL2Fil y := by
  have measGt: ∀ {y:ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => RLat.strictMonotoneLe (anti h)
  have finite: ∀ {g:ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t*g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t*g t) (Ioi 0) :=
    fun lamBinEnt g₀ le => ⟨(measurable_id'.mul lamBinEnt).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos:IntegrableOn (fun t => t*val (y t)) (Ioi 0) :=
    finite (measGt anti) (fun _ => CRL.padicNonneg _) <| eNNRealLeC
      (fun n => measurable_id'.mul (measGt (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendstoGtTop8 ht).const_mul t))
      (.of_forall fun n => (ioiLeReal (u n)).trans (ENNReal.ofReal_le_ofReal (valLePow n)))
  have neg:IntegrableOn (fun t => t*(totalRank L-val (y (-t)))) (Ioi 0) :=
    finite (((measGt anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CRL.leTopNonnegLe _)) <|
      eNNRealLeC (fun n => measurable_id'.mul (((measGt (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendstoGtTop8 ht).const_sub _).const_mul t))
        (.of_forall fun n => (ioiLeReal2 (u n)).trans (ENNReal.ofReal_le_ofReal (valLePow n)))
  refine ⟨anti, left, CRL.aEqTop (sub_nonpos.1 (le_of_eq ?_)), CRL.aEqBot (le_of_eq ?_), pos, ?_⟩
  · exact cEqZero17 neg (sub_nonneg.2 (CRL.leTopNonnegLe _))
      fun t => sub_le_sub_left (RLat.strictMonotoneLe (le_iSup y _)) _
  · exact cEqZero17 pos (CRL.padicNonneg _) fun t => RLat.strictMonotoneLe (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg
/-- 由integral_mono推得intBd10 -/
theorem intBd10 (x y:L2F L): ∫ s, s^2 ∂x.rankMes ≤ 2*l2Dist x y^2+2 * ∫ s, s^2 ∂y.rankMes := by
  have i₁ := (memGtMes3 x y).integrable_sq.const_mul 2
  have i₂ := (memGtMes2 x y).integrable_sq.const_mul 2
  rw [← mapMes x y, ← mapsndMes x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), powEqMes, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (memGtMes x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1-2*p.2)]
/-- 用积分控制和 -/
theorem addLeStep (x y v:L2F L) (r:ℝ) :
    integratedRank x y r+integratedRank y x r ≤ integratedRank x v r+integratedRank v x r + ∫ a, rkDist (v.step a) (y.step a) := by
  have h₁ := addBd146 x v y r 0
  have h₂ := addBd146 y v x 0 r
  have h₃ := integral_add (intgGtRel v y 0) (intgGtRel y v 0)
  simp only [add_zero, zero_add, sub_zero, ← rel2, integratedRank] at *
  linarith
/-- 把积分化为实数嵌入 -/
theorem ioiEqReal6 (x y:L2F L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRank x y r+integratedRank y x r) = ENNReal.ofReal (l2Dist x y^2/2) := by
  have int:IntegrableOn (fun r => integratedRank x y r+integratedRank y x r) (Ioi 0) := (intOnIoi x y).add (intOnIoi y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (valNonneg34 _ _ _) (valNonneg34 _ _ _)),
    powEqIoi, integral_add (intOnIoi x y) (intOnIoi y x), mul_div_cancel_left₀ _ two_ne_zero]
/-- 由单调性得l2Dist x y≤C -/
theorem cBd15 {x y:L2F L} {v:ℕ → L2F L} {C:ℝ} (hC:0 ≤ C)
    (lim:Tendsto (fun n => ∫ a, rkDist ((v n).step a) (y.step a)) atTop (𝓝 0))
    (valLePow: ∀ᶠ n in atTop, l2Dist x (v n) ≤ C):l2Dist x y ≤ C := by
  have conv: ∀ r, Tendsto (fun n => integratedRank x (v n) r+integratedRank (v n) x r) atTop (𝓝 (integratedRank x y r+integratedRank y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := addLeStep x y (v n) r
    have h₂ := addLeStep x (v n) y r
    simp only [supInfCommEq (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have eNNRealLeB := eNNRealLeC (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C^2/2))
    (fun n => (antitone3 x (v n)).measurable.fun_add (antitone3 (v n) x).measurable) (.of_forall conv)
    (valLePow.mono fun n hn => by
      rw [ioiEqReal6]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact ioiNonneg _ _))
  rw [ioiEqReal6, ENNReal.ofReal_le_ofReal_iff (by positivity)] at eNNRealLeB
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2
/-- 由dist_eq推得tendstoGtStep2 -/
theorem tendstoGtStep2 (p:L) {s:ℕ → L} {b:L} (h:Tendsto (fun n => rkDist (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => rkDist p (s n)) atTop (𝓝 (rkDist p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := relBd4 p (s n) b
  have h₂ := relBd4 p b (s n)
  rw [supInfCommEq b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith
/-- 选取y满足Tendsto -/
theorem tendstoGtTop41 (u:ℕ → L2F L) (h: ∀ N n m, N ≤ n → N ≤ m → l2Dist (u n) (u m) < (1/2)^N) :
    ∃ y, Tendsto (fun n => l2Dist (u n) y) atTop (𝓝 0) := by
  have sum:Summable fun n => l2Dist (u n) (u (n+1)) :=
    .of_nonneg_of_le (fun n => ioiNonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := antitoneEqIio ((summGtStep2 sum).mono fun a => tendstoGtTop62)
  have valLePow: ∀ n, ∫ s, s^2 ∂(u n).rankMes ≤ 2*1^2+2 * ∫ s, s^2 ∂(u 0).rankMes := fun n => by
    refine (intBd10 (u n) (u 0)).trans ?_
    gcongr
    exacts [ioiNonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y:L2F L := .ofIsFil s (antitoneMs anti left lim valLePow)
  have opTgt: ∀ n, ∀ᶠ m in atTop, l2Dist (u n) (u m) ≤ (1/2)^n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have midMem:Tendsto (fun n:ℕ => (1/2:ℝ)^n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one: ∀ n, ∫ a, rkDist ((u n).step a) (y.step a) ≤ √(totalRank L)*(1/2)^n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (intgGtStep9 _ y) (.of_forall fun a => valNonneg8 _ _)]
    refine eNNRealLeC (fun m => msGtStep2 (u n) (u m)) (lim.mono fun a => tendstoGtStep2 _)
      ((opTgt n).mono fun m hm => (eNNRealBd27 _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1:Tendsto (fun n => ∫ a, rkDist ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => valNonneg8 _ _) one (by simpa using midMem.const_mul √(totalRank L))
  exact ⟨y, squeeze_zero (fun n => ioiNonneg _ _) (fun n => cBd15 (by positivity) l1 (opTgt n)) midMem⟩
end APF.IntgMes
end
end

/- P.M11502 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.IntgMes
open RLat L2F
variable {L:Type*} [CRL L]
/-- 把rankMeas化为映射 -/
theorem mapMsGt {x y:L2F L} {φ:ℝ → ℝ} (hφ:Measurable φ)
    (h: ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c):rankMeas x y = x.rankMes.map fun s => (s, φ s) := by
  refine mesE x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← rankstep]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, CRL.val_bot, ← measureReal_empty (μ := x.rankMes)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← rankstep]
    congr 1
    ext s
    simp [hs]
/-- 用最大值定义normLePow -/
def normLePow (A δ s:ℝ):ℝ := max (-A) (min A (δ * ⌊s/δ⌋))
/-- 展开证normLePow可测 -/
theorem ms27 (A δ:ℝ):Measurable (normLePow A δ) := by unfold normLePow; fun_prop
/-- 分类，把rankMeas化为映射 -/
theorem inlBdE2 (x:L2F L) (A:ℝ≥0) {δ:ℝ} (hδ:0 < δ) :
    rankMeas x ((x.discretize δ 0 hδ).truncate A) = x.rankMes.map fun s => (s, normLePow A δ s) := by
  refine mapMsGt (ms27 A δ) fun b => ?_
  rw [stepE]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [normLePow, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)
/-- 分类时用和控制两项之差 -/
theorem subLeMax5 {A δ:ℝ} (hA:0 ≤ A) (hδ:0 < δ) (s:ℝ): |s-normLePow A δ s| ≤ δ+max (|s| - A) 0 := by
  have h₁:δ * ⌊s/δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂:s < δ*(⌊s/δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [normLePow, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith
/-- 证明积分的收敛性 -/
theorem tendstoGtTop82 {μ:Measure ℝ} [IsFiniteMeasure μ] (hμ:MemLp (fun s:ℝ => s) 2 μ) :
    Tendsto (fun n:ℕ => ∫ s, (s-normLePow n (1/(n+1)) s)^2 ∂μ) atTop (𝓝 0) := by
  have opTgt: ∀ (n:ℕ) s, |s-normLePow n (1/(n+1)) s| ≤ 1/(n+1)+max (|s| - n) 0 := fun n s =>
    subLeMax5 n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs:MemLp (fun s:ℝ => |s|) 2 μ := hμ.abs
  have bound:MemLp (fun s:ℝ => 1 + |s|) 2 μ := (memLp_const (1:ℝ)).add habs
  have measGt: ∀ n:ℕ, Measurable fun s => (s-normLePow n (1/(n+1)) s)^2 := fun n =>
    (measurable_id'.fun_sub (ms27 n (1/(n+1)))).pow_const 2
  have dom: ∀ (n:ℕ) s, ‖(s-normLePow n (1/(n+1)) s)^2‖ ≤ (1 + |s|)^2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((opTgt n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point: ∀ s, Tendsto (fun n:ℕ => s-normLePow n (1/(n+1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n:ℕ => 1/((n:ℝ)+1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := opTgt n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (measGt n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim
/-- 以积分表示距离平方 -/
theorem inlEqInt (x:L2F L) (A:ℝ≥0) {δ:ℝ} (hδ:0 < δ) :
    l2Dist x ((x.discretize δ 0 hδ).truncate A)^2 = ∫ s, (s-normLePow A δ s)^2 ∂x.rankMes := by
  rw [powEqMes, inlBdE2, integral_map (measurable_id'.prodMk (ms27 _ _)).aemeasurable
    (by fun_prop)]
/-- 由stepE推得rangeInlBd3 -/
theorem rangeInlBd3 (x:L2F L) {δ:ℝ} (hδ:0 < δ) (A:ℝ≥0) :
    (range ((x.discretize δ 0 hδ).truncate A).step).Finite := by
  refine (((finite_Icc ⌈(-A-0)/δ⌉ ⌈(A-0)/δ⌉).image fun k:ℤ => x.step (0+δ*k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [stepE]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a-0)/δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp
/-- 选取y满足各项条件 -/
theorem rangeStrictBd2 (x:L2F L) {ε:ℝ} (hε:0 < ε): ∃ y:L2F L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ l2Dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendstoGtTop82 (memLpA x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← inlEqInt x n (by positivity)] at hn
  refine ⟨_, rangeInlBd3 x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
end APF.IntgMes
end
end

/- P.M73108 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
variable {L:Type*} [CRL L]
/-- 通过recBotCoe构造withBotBotCoe -/
def withBotBotCoe (x:L2F L) (a:WithBot ℝ):L := WithBot.recBotCoe ⊤ x.step a
/-- 按定义得x.withBotBotCoe⊥=⊤ -/
@[simp] theorem botEqTop (x:L2F L):x.withBotBotCoe ⊥ = ⊤ := rfl
/-- 展开得x.withBotBotCoe a=x.step a -/
@[simp] theorem step49 (x:L2F L) (a:ℝ):x.withBotBotCoe a = x.step a := rfl
/-- 对a归纳证x.withBotBotCoe反单调 -/
theorem antitone18 (x:L2F L):Antitone x.withBotBotCoe := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)
/-- 用条件集定义mvPEqLam -/
def mvPEqLam (a:WithBot ℝ):Set ℝ := {t | a ≤ t}
/-- 推出mvPEqLam⊥=univ -/
@[simp] theorem botEqUniv:mvPEqLam ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
/-- 用外延性得mvPEqLam a=Ici a -/
@[simp] theorem ici5 (a:ℝ):mvPEqLam a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
/-- 用外延性，将mvPEqLam化为交 -/
theorem maxEqInter (a b:WithBot ℝ):mvPEqLam (max a b) = mvPEqLam a ∩ mvPEqLam b :=
  Set.ext fun t => max_le_iff (c := (t:WithBot ℝ))
/-- 归纳得MeasurableSet (mvPEqLam a) -/
theorem msSet16 (a:WithBot ℝ):MeasurableSet (mvPEqLam a) := by
  induction a <;> simp
/-- 由WithBot构造DepDist -/
abbrev DepDist := WithBot ℝ × WithBot ℝ
/-- 由mvPEqLam构造distBd4 -/
def distBd4 (p:DepDist):Set (ℝ × ℝ) := mvPEqLam p.1 ×ˢ mvPEqLam p.2
/-- 用交定义distBd6 -/
def distBd6 (x y:L2F L) (p:DepDist):L := x.withBotBotCoe p.1 ⊓ y.withBotBotCoe p.2
/-- 推出MeasurableSet (distBd4 p) -/
theorem msBd (p:DepDist):MeasurableSet (distBd4 p) := (msSet16 _).prod (msSet16 _)
/-- 按定义，将distBd4化为交 -/
theorem distBdE19 (p q:DepDist):distBd4 (p ⊔ q) = distBd4 p ∩ distBd4 q := by
  rw [distBd4, distBd4, distBd4, prod_inter_prod, ← maxEqInter, ← maxEqInter]; rfl
/-- 对a归纳，把real化为val -/
theorem realEqBd (x y:L2F L) (p:DepDist):(rankMeas x y).real (distBd4 p) = val (distBd6 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [distBd4, distBd6, botEqUniv, ici5, botEqTop, step49, inf_top_eq,
    top_inf_eq, jointIci, mesEqStep2, mesEqStep3]
  rw [univ_prod_univ, mesId5, totalRank]
/-- 把交化为上确界 -/
theorem supE17 (x y:L2F L) (s t:Finset DepDist) :
    s.sup (distBd6 x y) ⊓ t.sup (distBd6 x y) = (s ×ˢ t).sup fun q => distBd6 x y (q.1 ⊔ q.2) :=
  sup5 x.antitone18 y.antitone18 s t
/-- 对s归纳，把val化为real -/
theorem supEqMes (x y:L2F L) {J:Type*} (s:Finset J) (p:J → DepDist) :
    val (s.sup fun j => distBd6 x y (p j)) = (rankMeas x y).real (⋃ j ∈ s, distBd4 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CRL.val_bot]
  | insert j s _ ih =>
    have meet:(s.sup fun i => distBd6 x y (p i)) ⊓ distBd6 x y (p j) = s.sup fun i => distBd6 x y (p i ⊔ p j) := by
      have := supE17 x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter:(⋃ i ∈ s, distBd4 (p i)) ∩ distBd4 (p j) = ⋃ i ∈ s, distBd4 (p i ⊔ p j) := by
      simp only [distBdE19, iUnion_inter]
    have h₁ := RLat.val_sup_add_val_inf (s.sup fun i => distBd6 x y (p i)) (distBd6 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := rankMeas x y) (s := ⋃ i ∈ s, distBd4 (p i)) (msBd (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← realEqBd] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith
/-- 在子模系中要求存在有限集 -/
def DepTauDep (x y:L2F L) (U:L) (A:Set (ℝ × ℝ)):Prop :=
  ∃ s:Finset DepDist, U = s.sup (distBd6 x y) ∧ A = ⋃ p ∈ s, distBd4 p
namespace DepTauDep
variable {x y:L2F L} {U V:L} {A B:Set (ℝ × ℝ)}
/-- 化简得DepTauDep x y⊥∅ -/
theorem numEqOne:DepTauDep x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
/-- 构造DepTauDep所需见证 -/
theorem distBd144 (p:DepDist):DepTauDep x y (distBd6 x y p) (distBd4 p) := ⟨{p}, by simp, by simp⟩
/-- 化简得DepTauDep x y⊤univ -/
theorem top:DepTauDep x y ⊤ univ := by simpa [distBd6, distBd4] using distBd144 (x := x) (y := y) (⊥, ⊥)
/-- 推出DepTauDep x y (U⊔V) (A ∪ B) -/
theorem smEqTop (h:DepTauDep x y U A) (h':DepTauDep x y V B):DepTauDep x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
/-- 推出DepTauDep x y (U⊓V) (A ∩ B) -/
theorem degLeN (h:DepTauDep x y U A) (h':DepTauDep x y V B):DepTauDep x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [supE17, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [distBdE19, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
/-- 推出val U=(rankMeas x y).real A -/
theorem evalEqC (h:DepTauDep x y U A):val U = (rankMeas x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact supEqMes x y s id
/-- 按定义得MeasurableSet A -/
theorem msSet10 (h:DepTauDep x y U A):MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => msBd p
/-- 对a归纳得U∈𝒜 -/
theorem zModIff (h:DepTauDep x y U A) {𝒜:Sublattice L} (bot: ⊥ ∈ 𝒜) (top: ⊤ ∈ 𝒜) (hx: ∀ a, x.step a ∈ 𝒜)
    (hy: ∀ a, y.step a ∈ 𝒜):U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key: ∀ z:L2F L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.withBotBotCoe a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end DepTauDep
end L2F
end APF
end
end

/- P.M56010 -/
section
open Matrix
noncomputable section
namespace APF.PreTop
variable {R T:Type} [CommRing R] [Preorder T]
/-- 要求a j≤a' j' -/
def IncH {ν ν':Type} (a':ν' → T) (a:ν → T) (θ:Matrix ν' ν R):Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'
/-- 要求SmInc含mem及核 -/
structure SmInc {W:Type} [AddCommGroup W] [Module R W] (U:T → Submodule R W) {ν μ:Type} [Fintype ν]
    [Fintype μ] (a:ν → T) (k:Matrix μ ν R) (y:ν → W):Prop where
  mem: ∀ j, y j ∈ U (a j)
  ker:arAct W k y = 0
  lift: ∀ {ν':Type} [Fintype ν'] (a':ν' → T) (z:ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ:Matrix ν' ν R, IncH a' a θ ∧ ∀ {σ:Type} (s:Matrix σ ν' R) (c:Matrix σ ν R),
      arAct W s z = arAct W c y → ∃ l:Matrix σ μ R, s*θ = c+l*k
variable (R T) in
/-- 给出一般位置条件 -/
abbrev GeneralPositionA:Type := ∀ x:(ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2
/-- 用条件集定义finEqRk -/
def finEqRk {ν:Type} (a:ν → T) (t:T):Submodule R (ν → R) := {
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}, add_mem' hu hvAux n h := by simp [hu n h, hvAux n h]
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp [hu n h] }
variable (R) in
/-- 由Submodule.pi构造smPosition -/
def smPosition (t:T):Submodule R (GeneralPositionA R T) := Submodule.pi Set.univ fun x => (finEqRk x.1 t).map x.2.mkQ
/-- 化简证属于smPosition的判据 -/
theorem iffMkSm {t:T} {w:GeneralPositionA R T}:w ∈ smPosition R t ↔ ∀ x, ∃ u ∈ finEqRk (R := R) x.1 t, x.2.mkQ u = w x := by
  simp only [smPosition, Submodule.mem_pi, Set.mem_univ, forall_const, Submodule.mem_map]
/-- 一般位置中smPosition单调 -/
theorem monotoneSm2:Monotone (smPosition R:T → Submodule R (GeneralPositionA R T)) := fun _ _ h _ hw =>
  iffMkSm.2 fun x =>
    let ⟨u, hu, e⟩ := iffMkSm.1 hw x
    ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩
/-- 反证证smPosition为顶元 -/
theorem top19 [OrderTop T]:smPosition R (⊤ : T) = ⊤ := top_unique fun w _ =>
  iffMkSm.2 fun x =>
    let ⟨u, e⟩ := x.2.mkQ_surjective (w x)
    ⟨u, fun _ hn => absurd le_top hn, e⟩
/-- 用外延性得SmInc U a k y -/
theorem smMkQ {W:Type} [AddCommGroup W] [Module R W] {U:T → Submodule R W} {ν μ:Type}
    [Fintype ν] [Fintype μ] [DecidableEq ν] {a:ν → T} {k:Matrix μ ν R} {y:ν → W} (hy: ∀ j, y j ∈ U (a j))
    (hk:arAct W k y = 0) (φ:W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ: ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU: ∀ t, ∀ w ∈ U t, ∃ u ∈ finEqRk (R := R) a t, Submodule.mkQ _ u = φ w):SmInc U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose θ hθ hConeEquiv using fun j => hU _ _ (hz j)
  refine ⟨of θ, fun j' j h => of_not_not fun h' => h (hθ j' j h'), fun {σ} s c h => ?_⟩
  have mulLeAdd: ∀ m, (s*of θ) m-c m ∈ LinearMap.range k.vecMulLinear := fun m => by
    have e := congrArg φ (congrFun h m)
    simp only [arEqSum, map_sum, map_smul, ← hConeEquiv, hφ] at e
    simp only [← map_smul, ← map_sum] at e
    have e₁:(s*of θ) m = ∑ j', s m j' • θ j' := by
      ext j
      simp [Matrix.mul_apply]
    have e₂:c m = ∑ j, c m j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    rw [← Submodule.Quotient.eq, e₁, e₂]
    exact e
  choose l hl using mulLeAdd
  refine ⟨of l, Matrix.ext fun m j => ?_⟩
  have e := congrFun (hl m) j
  rw [Pi.sub_apply, eq_sub_iff_add_eq] at e
  rw [← e, add_comm]
  rfl
/-- 推出∃y,SmInc (smPosition R) a k y -/
theorem ncardEqMap [OrderTop T] {ν μ:Type} [Fintype ν] [Fintype μ] (a:ν → T) (k:Matrix μ ν R) :
    ∃ y, SmInc (smPosition R) a k y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ν
  let S:Submodule R (ℕ → R) := (LinearMap.range k.vecMulLinear).comap (LinearMap.funLeft R R e)
  let x:(ℕ → T) × Submodule R (ℕ → R) := (Function.extend e a fun _ => ⊤, S)
  let inc:(ℕ → R) →ₗ[R] GeneralPositionA R T := LinearMap.single R (fun x:(ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) x ∘ₗ
    S.mkQ
  have hMvPEqK: ∀ u, inc u x = S.mkQ u := fun u => Pi.single_eq_same x _
  have hIncDistinct: ∀ u, ∀ x' ≠ x, inc u x' = 0 := fun u x' h =>
    Pi.single_eq_of_ne (M := fun x:(ℕ → T) × Submodule R (ℕ → R) => (ℕ → R) ⧸ x.2) h _
  have hInrIff: ∀ j, x.1 (e j) = a j := he.extend_apply a fun _ => ⊤
  have hbasis: ∀ j, LinearMap.funLeft R R e (Pi.single (e j) 1) = Pi.single j 1 := fun j => by
    ext i
    simp [LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => inc (Pi.single (e j) 1), smMkQ (fun j => iffMkSm.2 fun x' => ?_) ?_
    (S.mapQ _ (LinearMap.funLeft R R e) le_rfl ∘ₗ LinearMap.proj x) (fun j => ?_) fun t w hw => ?_⟩
  · by_cases h:x' = x
    · subst h
      refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, (hMvPEqK _).symm⟩
      rintro rfl
      exact hn (hInrIff j).le
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (hIncDistinct _ _ h).symm⟩
  · funext m
    have hm: ∑ j, k m j • (Pi.single (e j) 1:ℕ → R) ∈ S := by
      refine ⟨Pi.single m 1, ?_⟩
      simp only [map_sum, map_smul, hbasis]
      ext j
      simp [Pi.single_apply]
    simp only [arEqSum, ← map_smul, ← map_sum, Pi.zero_apply]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hm, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, hMvPEqK, ← hbasis]
    rfl
  · obtain ⟨u, hu, euA⟩ := iffMkSm.1 hw x
    refine ⟨u ∘ e, fun j hj => hu (e j) ?_, ?_⟩
    · rwa [hInrIff]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, ← euA]
      rfl
end APF.PreTop
end
end

/- P.M26075 -/
section
section
namespace AbcStatement
/-- 逐分支定义tower -/
def tower:ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => 2^tower h x
end AbcStatement
end
end
