import Conjectures.Goldbach.AlreadRationalInjection.Foundation.MetricLimits

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：复用有理数根基界及数域判别式估计的移植成果，重排依赖，适配 4.36.0，补充中文说明。
每节编号对应 Arithmetic/project-13/src 中同名原文件，供第三项目的有理数单射证明使用。
-/

/-! 变换基域并比较投影。 -/

/- P.M31527 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L] {P : Sublattice L} {d : L → ℝ}
/-- 用归纳法证明 V c - V a ≤ ∫ b in a..c, r b。 -/
theorem subLeIntegral {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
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
/-- 用线性估计证明左端表达式等于 ∫ b in a..c, val (s b)。 -/
theorem mulEqIntegral_3 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := subEqIntg (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => strictMonotoneLe (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith
/-- 证明极化配对的等式。 -/
theorem topGtMatrix (x : L2F L) (a : ℝ) : IioCond ⊤ (fun S => cPair (ofLatEl S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (sLeStep_2 x a S).1⟩
/-- 给出 cPair (ofLatEl S) x 的上界。 -/
theorem matBd113 (S : L) (x : L2F L) : cPair (ofLatEl S) x ≤ radius x * √(val S) := by
  have := matTop S ⊥ x
  rw [matEqZero16, sub_zero, RLat.supInfCommEq, RLat.subE3 bot_le, CRL.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 由双向不等式得到IsL2Fil的比较关系。 -/
theorem readGt2 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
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
variable {s : ℝ → L} (hd : SublatticeBotMemTopMemIioData P d) (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {R : ℝ} {x : L2F L}
  (hx : LowS x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid
/-- 逐步推得 cPair (ofLatEl (s a)) x ≤ d (s a) 等条件。 -/
theorem matrixBound_129 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    cPair (ofLatEl (s a)) x ≤ d (s a) ∧ cPair (ofLatEl (s a)) x - cPair (ofLatEl ⊤) x ≤ d (s a) - d ⊤ := by
  have statement_eq_proof_type : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hvAux => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hvAux)]
  constructor
  · have e₁ := mulEqIntegral_3 anti max h₂
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : cPair (ofLatEl (s R)) x ≤ R * val (s R) := by
      refine (matBd49 _ (y := const R) fun b => ?_).trans_eq (by rw [matE, matEqMul, matIdEq])
      rcases le_or_gt b R with h | h
      · rw [constEqTop2 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [statement_eq_proof_type a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CRL.val_bot] at h₃
    linarith
  · have e₁ := mulEqIntegral_3 anti max h₁.le
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₁.le
    rw [statement_eq_proof_type (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]
/-- 逐步推得 radius x ≤ |B|。 -/
theorem memStepLe (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) : radius x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, cPair (ofLatEl (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (matrixBound_129 hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, matEqZero16, hd.bot]
  have neg : ∀ a ≤ 0, cPair (ofLatEl (x.step a)) x - cPair (ofLatEl ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (matrixBound_129 hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), cPair (x.discretize δ 0 hδ) x ≤ B * radius (x.discretize δ 0 hδ) := fun δ hδ => by
    rw [degTopGt]
    refine (degEqPairEqLe (matEqZero16 x) hd.bot (hx.rangeInlBound_2 hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.rangeInlBound_2 hδ) fun a => mem _)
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
/-- 逐步推得积的等式。 -/
theorem integrableOnGtIoi_10 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → L2F L} (hx : ∀ n, radius (x n) ≤ C)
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
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => ioiLeReal _, ?_⟩
  have neg := eNNRealLeB (fun n a => a * (totalRank L - val ((x n).step (-a)))) (fun a => a * (totalRank L - val (s (-a))))
    (fun n => measurable_id.mul (((measGt _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((measGt _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (leTopNonnegLe _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => ioiLeReal2 _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg
section Max
variable (hd : SublatticeBotMemTopMemIioData P d) {h : L2F L} (max : ∀ a, IioCond P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB
/-- 分情况证明 d S ≤ cPair (ofLatEl S) h。 -/
theorem matrixBound_172 {S : L} (hS : S ∈ P) : d S ≤ cPair (ofLatEl S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => strictMonotoneLe (inf_le_inf_left S (h.anti e))
  have botBotGt : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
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
    have h₁ := subLeIntegral (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) botBotGt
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
/-- 给出 cPair (ofLatEl (h.step a)) h 的上界。 -/
theorem matrixLeStep_4 (a : ℝ) : cPair (ofLatEl (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendstoGtStep6 h).sqrt).const_mul (radius h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := mulEqIntegral_3 h.anti max hn
  have e₂ := mulEqIntegral_3 h.anti (topGtMatrix h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := matBd113 (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (padicNonneg (h.step n))
  rw [hd.bot, CRL.val_bot] at h₃
  linarith
end Max
/-- 分情况证明 d S ≤ B * √(val S)。 -/
theorem mulBoundAux_101 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (ofLatEl S) (rangeStep_5 S) fun a => by rw [stepEqBot2]; split_ifs <;> assumption
  rwa [stepIocEq h0, ← Real.sqrt_sq (valNN _), pow5] at this
/-- 选取 h 使 (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h)。 -/
theorem SublatticeBotMemTopMemIioData.filterEqLim (hd : SublatticeBotMemTopMemIioData P d) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) :
    ∃ h : L2F L, (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = cPair (ofLatEl (h.step a)) h) ∧
      radius h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.evalEqTotalDeg
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → L2F L := fun n => .ofIsFil _ (readGt2 anti left (pos n).le)
  have exComputableCase : ∀ n, LowS (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, radius (x n) ≤ |B| := fun n => memStepLe hd anti max (exComputableCase n) (mid n) (pos n) hB
  have int := integrableOnGtIoi_10 anti norm mid
  let h : L2F L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ cPair (ofLatEl S) h := fun S hS =>
    matrixBound_172 (h := h) hd max (fun _ => mulBoundAux_101 hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (matrixLeStep_4 (h := h) hd max a)⟩, ?_⟩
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

/- P.M42501 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 选取 P 使 (∀ S, S ∈ P ↔ deg S ≠ ⊥)。 -/
private theorem DegBot.degBoundAux_8 {deg : L → EReal} (hd : DegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
/-- 用反证法证明 (c : EReal) ≤ deg T。 -/
private theorem DegBot.eLeDeg {deg : L → EReal} (hd : DegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RLat.rkDist S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RLat.metSpace (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, opTgt⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (opTgt (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
/-- 选取 h 使 DegMat deg h。 -/
theorem DegBot.degBoundAux_10 {deg : L → EReal} (hd : DegBot deg) (B : ℝ) (hB : ∀ x : L2F L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2F L, DegMat deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degBoundAux_8
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2F L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLiminfLe.SublatticeBotMemTopMemIioData P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c opTgt => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.eLeDeg fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := opTgt ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLiminfLe.mulBoundAux_101 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
/-- 求出 ∑ i ∈ s, (f i : EReal) 的等价表达式。 -/
private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
/-- 选取 h 使 DegMat deg h。 -/
theorem degBoundAux_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L), Antitone S →
      (∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2F L, DegMat deg h := by
  refine (DegBot.degBoundAux_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDeg f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLiminfLe.succEq_4 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matE, degTopGt, sum _ (ValBotLiminfLe.matEqZero16 z), top3]
    simp only [matE z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2F L}
end L2F
end APF
end
end

/- P.M84332 -/
section
end

/- P.M87291 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
/-- 将 left_inv、wMembership_3 等组织成一组数据。 -/
structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v
/-- 选取 t 使 IsFrame b t s。 -/
theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvAux => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvAux⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]
section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}
/-- 逐点验证arAct的等式。 -/
theorem arithmeticActionEq_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arAct W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]
/-- 逐点验证 arAct W t y = ∑ j, fun k => t k j • y j。 -/
theorem arithmeticActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arAct W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arEqSum]
/-- 逐点验证k的等式。 -/
theorem arithmeticActionEq_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arAct W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arEqSum, mulVec, dotProduct]
end Action
variable {M : FMS.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}
/-- 给出 submodPowerSeries 的逐点定义。 -/
abbrev submodPowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSMS.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}
/-- 证明 (fun i => v i • w) ∈ (U.pow κ).1。 -/
theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSMS.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.evalSm3.2 fun i => U.1.smul_mem (v i) hw
/-- 求出 ((U.pow (Fin r)).map t).1 的等价表达式。 -/
theorem IsFrame.leAntisymmSubmodEq (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodPowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.evalSm3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvAux, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithmeticActionEq_27, h.fix v hvAux]⟩
/-- 求出 rank ((U.pow (Fin r)).map t : M.Sub ι) 的等价表达式。 -/
theorem IsFrame.subEqMul_2 (h : IsFrame b t s) (U : M.Sub Unit) : rank ((U.pow (Fin r)).map t : M.Sub ι) = r * rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arAct M.toSMS.W t y = 0 := hy
    have := congrArg (arAct M.toSMS.W s) e
    rwa [arAct4, h.left_inv, arEqEval, map_zero] at this
  have := rankMapKer t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FMS.rank_bot, add_zero, subEqCard2, Fintype.card_fin] at this
  exact this.symm
/-- 逐点验证x的等价条件。 -/
theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSMS.W} :
    x ∈ submodPowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSMS.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmodEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithmeticActionEq_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arAct _ s x, Sub.arMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithmeticActionEq_85 l t (arAct _ s x)
    rw [arithmeticActionEq_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i
end APF.PPM.WittGeo.EvalQ
end
end

/- P.M32817 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SASupp
variable {ι : Type} (G : SASupp M ι)
/-- 改写后证明 G.midFldGt Set.univ = ⊤。 -/
theorem univEqTop : G.midFldGt Set.univ = ⊤ := by rw [midFldGt, univEqOne2, Sub.aId4]
end SASupp
section monotoneL
variable {ι : Type} [Fintype ι]
/-- 构造满足子模条件的 S。 -/
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := EvalQ.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmodEq U⟩
/-- 以 (subEqEval b U).choose 定义此量。 -/
def single2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
/-- 求出 (single2 b U).1 的等价表达式。 -/
private theorem singleEqEq_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (single2 b U).1 = EvalQ.submodPowerSeries b U :=
  (subEqEval b U).choose_spec
/-- 改写后证明single2的等价条件。 -/
theorem singleEqIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    single2 b U ≤ S ↔ ∀ v ∈ b, U.colImage v ≤ S := by
  rw [Sub.iffIffConst, singleEqEq_11, Submodule.span_le]
  exact ⟨fun h v hvAux x hx => h ⟨v, hvAux, Sub.scalarImIff.1 hx⟩, fun h x ⟨v, hvAux, hx⟩ => h v hvAux (Sub.scalarImIff.2 hx)⟩
/-- 求出 single2 (b ⊔ b') U 的等价表达式。 -/
theorem singleEqEq_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊔ b') U = single2 b U ⊔ single2 b' U := by
  refine le_antisymm (singleEqIffScalarColumnImage.2 fun v hvAux x hx => ?_) (sup_le
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvAux))
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvAux)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvAux
  obtain ⟨w, hw, rfl⟩ := Sub.scalarImIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleEqIffScalarColumnImage.1 le_rfl c hc (Sub.scalarImIff.2 ⟨w, hw, rfl⟩),
    _, singleEqIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarImIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
/-- 求出 single2 (b ⊓ b') U 的等价表达式。 -/
theorem singleEqEq_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊓ b') U = single2 b U ⊓ single2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, singleEqEq_11, EvalQ.dualIff_2, forall_and]
    exact and_and_left
/-- 求出 rank (single2 b U) 的等价表达式。 -/
theorem singleEqRk (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (single2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalQ.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleEqEq_11 b U).trans (h.leAntisymmSubmodEq U).symm))
end monotoneL
section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
end Matrix2g
end APF.PPM.WittGeo
end
end

/- P.M91773 -/
section
end

/- P.M93406 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSMS.Sub ι} {n : T.toSMS.Sub Unit}
/-- 用线性估计证明 φ 非负。 -/
theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatSys.strictGtInt Unit).monotone
    (show (⟨_, hSTendstoMem φ smsSubMem2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) smsSubMem2⟩ from h)
  simp only [intE6 _ smsSubMem2, Fintype.card_unit, Nat.cast_one] at this
  linarith
/-- 给出 T.rel (T.scale (-φ) S') (n.pow ι) 的上界。 -/
theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.locRank S' - T.locRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe hn
  refine (T.relBd2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relE _ _).le)
  have hw := hS'.relLeReal2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subA, ← relEqReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scaleC _ _ hSSIdMem)),
    supMemHSEq _ hS.1 (T.scaleC _ _ hSSIdMem), ← CSys.singleEqMul _ _ hSSIdMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBd _ (sup_le_sup_left ho _)).trans hw
end APF.ZeroNeTopSupMem
end
end

/- P.M88024 -/
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {n : T.toSMS.Sub Unit}
variable {A A' B B' : T.toSMS.Sub Unit}
/-- 给出 dist x x' ^ 2 的上界。 -/
theorem oneLeCard (x x' : T.toLatSys.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rA3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rA3,
          dropEqZero x.pt.2 h₂' h₁         rA3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith
end APF.ZeroNeTopSupMem
end
end

/- P.M58991 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T : CSys) {ι κ : Type} [Fintype ι] [Fintype κ]
variable {T} {S S' : T.toSMS.Sub ι} {n n' : T.toSMS.Sub Unit}
/-- 给出 |T.limTop2 S' n - T.limTop2 S n| 的上界。 -/
theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BddDegA n φ) : |T.limTop2 S' n - T.limTop2 S n| ≤ φ * (T.locRank S' - T.locRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relNe14 hS' hn _) (T.relBd3 ((monotoneA _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relNe14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapNeE hS hn hb.2, comapNeE hS' hn hb.2, comapNeEqRel3 hS hn, comapNeEqRel3 hS' hn, abs_le]
  constructor <;> linarith
/-- 给出 dist x x' ^ 2 的上界。 -/
theorem distLeRel (x x' : T.toLatSys.X) {φ : ℝ} (h : T.BddDegA x.pt.1 φ) (h' : T.BddDegA x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  oneLeCard x x' h.1 h.2 h'.1 h'.2
end CSys
end APF
end
end

/- P.M75980 -/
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
/-- 化简后得到 (ackMem K).Q f = 1。 -/
@[simp] theorem ackMembershipEqOne (f : ℕ) : (ackMem K).Q f = 1 := by simp [Q, ackMem]
end Frobenius
end BinFm
end APF
end
end

/- P.M86677 -/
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
/-- 证明 (ackMem K).down f s = s。 -/
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end

/- P.M38925 -/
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
/-- 求出 𝔟.intSubr g z 的等价表达式。 -/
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
/-- 逐步推得 (c.fiber p).rankMes = (c.fiber p').rankMes。 -/
theorem SaturatedFil.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMes = (c.fiber p').rankMes :=
  L2F.mesIciEq _ fun a => (L2F.rankstep _ a).trans (((c.step a).tendstoUniqueEq hp').trans ((c.step a).tendstoUniqueEq hp).symm)
include hg
/-- 求出 𝔟.intSubr g z 的等价表达式。 -/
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

/- P.M21712 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
namespace Action
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
/-- 求出 * (T.X ≃ᵢ T.X), ∀ g n, mv g n 的等价表达式。 -/
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBdSubty g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBdSubty g
      invFun := a.shiftBdSubty g⁻¹
      left_inv := fun n => by rw [← mul475, inv_mul_cancel, nE21]
      right_inv := fun n => by rw [← mul475, mul_inv_cancel, nE21]
      isometry_toFun := a.iso3 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mul475 g h), fun _ _ => rfl⟩
end Action
end CSys
end APF
end
end

/- P.M09174 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 选取 n 使 val x - val n < ε。 -/
theorem RLat.subStrictBound_5 {L : Type*} [Lattice L] [RLat L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsLUB dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => RLat.strictMonotoneLe (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvAux.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩
namespace CSys
variable {T : CSys}
/-- 将 mem、bdd 等组织成一组数据。 -/
structure DerMid (T : CSys) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BddDegA n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  rkEqSm : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty
/-- 证明 T.o ∈ T.L Unit。 -/
theorem nMem : T.o ∈ T.L Unit := nId T.o ▸ T.pow_mem Unit
/-- 证明 T.o ∈ T.C Unit。 -/
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nMem
/-- 逐步推得 T.BddDegA n φ'。 -/
theorem BddDegA.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BddDegA n φ) (le : φ ≤ φ') : T.BddDegA n φ' :=
  ⟨(subNonnegLe le lubMem).trans h.1, h.2.trans (subNonnegLe (neg_le_neg le) lubMem)⟩
/-- 求出 (T.rel S S').toReal 的等价表达式。 -/
theorem relEqIntegralEq {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toLatSys.logIdx S - T.toLatSys.logIdx S' := by
  rw [← comapNeEqInt hS hS', comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
/-- 改写后证明 (x.shift s).pt.1 = T.scale (-s) x.pt.1。 -/
theorem shiftE2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]
  rfl
namespace DerMid
variable {P : Set (T.Sub Unit)} (h : T.DerMid P)
include h
/-- 逐步推得 x ∈ closure {x : T.X | x.pt.1 ∈ P}。 -/
theorem xIndep {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hLe_70⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hLub, hψ, hEvalEqZero_2⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.BddDegA n ψ := fun n h₁ h₂ =>
    ⟨(subNonnegLe hEvalEqZero_2 lubMem).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (subNonnegLe (neg_le_neg hψ) lubMem)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hLe_70⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neZeroAux_7 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hLe_70⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    RLat.subStrictBound_5 dir neZeroAux_7 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mvPId10 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (distLeRel x x' (bdd _ hLe_70 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, relEqIntegralEq x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt
/-- 逐步推得左端元素属于 closure {x : T.X | x.pt.1 ∈ P}。 -/
theorem closureMembership_4 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPt x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Pt.isLUBGtShift x x' hτ
  have mem : ∀ s : ℝ, (ShiftLat.shift (τ * s) x.pt ⊓ ShiftLat.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shiftE2 (τ * s) x ▸ h.rkEqSm _ hx _) _ (shiftE2 (-(1 - τ) * s) x' ▸ h.rkEqSm _ hx' _)
  refine h.xIndep (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, hSTendstoMem _ nMem⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)
/-- 证明ClNonemp的归属条件。 -/
theorem closureMembership_2 : ClNonemp (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hMemClosureIffSeqLimit_3⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hHaMemClosureIffSeqLimit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendstoGt7 hMemClosureIffSeqLimit_3 hHaMemClosureIffSeqLimit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.closureMembership_4 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mvPId10 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩
/-- 改写后证明x的归属条件。 -/
theorem xMemClosure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatSys.logIdx x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLat.rank (T.L Unit) = 1 := Nat.cast_one
  have intE : Tendsto (fun i => (a i).intE) atTop (𝓝 0) := h0 ▸ (L2Pt.contInt.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).intE)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using intE.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, L2Pt.dist43, rank]
    simp
  · exact (shiftE2 _ _ ▸ h.rkEqSm _ (ha i) _ :)
  · change ((a i).shift (-(a i).intE)).intE = 0
    rw [L2Pt.int9, rank, mul_one, add_neg_cancel]
end DerMid
end CSys
end APF
end
end

/- P.M88228 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
section PP
variable {M : SMS.{u} R}
/-- 化简后得到矩阵的等式。 -/
theorem matEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  classical
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
end PP
variable {N : LatSys.{u} R}
end APF.DepCondL
end
end

/- P.M17746 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
variable {C : CSys} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
/-- 求出 C.scale φ (C.o.pow ι) 的等价表达式。 -/
private theorem app8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
/-- 由双向不等式得到 S = S'。 -/
private theorem sE16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subA φ S = C.subA φ S') : S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)
/-- 求出 C.subA φ (C.scale t S) 的等价表达式。 -/
private theorem sub22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subA φ (C.scale t S) = C.scale t (C.subA (φ - t) S) :=
  C.scale_sup_scale t φ S hS
/-- 改写后证明 C.subA φ C.o = C.o。 -/
private theorem appEqSupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subA φ C.o = C.o := by
  rw [subA, app8, sup_eq_left]
  simpa only [DepCondL.negZeroEq, SMS.Sub.nId] using DepCondL.antitoneGt (N := C.toLatSys) (ι := Unit) h
end CSys
namespace PreShift
variable {T : Type} [Preorder T] (τ : PreShift T)
namespace Real
variable {τ} (R : τ.Real)
/-- 由双向不等式得到 R.U l = R.U l'。 -/
private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)
/-- 化简后得到矩阵的等式。 -/
private theorem submodSystemEq_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SMS.Sub.isUnitGtElim v fun i => R.C.subA (φ i) (R.U (l i))) = SMS.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondL.matEqInl, h₁, h₂, CSys.subA, DepCondL.unfoldUniv, SMS.Sub.nId]
/-- 改写后证明R.C.toLatSys.logIdx的等式。 -/
private theorem int7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (CSys.tendstoGtInt hl)
    ((CSys.tendstoGtInt hl').congr fun φ => by rw [R.value, R.value, h])
end Real
/-- 选取 a 使 a.app g (R.U l) = R.U (ψ g l)。 -/
theorem Real.subEqApp {τ : PreShift T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEq6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subA (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subA φ (R.U l)) := fun t φ l => by
    rw [CSys.sub22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subA p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvAux => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submodSystemEq_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEq6, neg_neg, R.unitA]
      have e₂ := R.submodSystemEq_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitA]
      rw [e₁, e₂]
      exact R.int7 _ (e₂ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitA, CSys.appEqSupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitA, CSys.appEqSupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEq6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => CSys.sE16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), CSys.subA, CSys.subA, a.sup g _ (R.mem l) _ (R.C.scaleC _ _ CSys.hSSIdMem),
    a.scale g _ _ CSys.hSSIdMem, a.o]
end PreShift
end APF
end
end

/- P.M18843 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 给出 placeAux_4 的逐点定义。 -/
def placeAux_4 (T : CSys) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSMS.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOver4 : ∀ S, T.locRank (grpOver S) = val S) : GeoPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOver4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Pt.o, trivial⟩⟩
  realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.1
  isLUB_realizeFilt := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.2
open CSys.ClCmp
/-- 用v.totalRank_eq_one定义 pre。 -/
private def pre : v.T.ClCmp 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
/-- 证明 v.realize ⊥ = ⊥。 -/
theorem subEqBot : v.realize ⊥ = ⊥ := v.pre.subEqBot
/-- 证明 v.isUnitIffEval y ∈ v.B。 -/
theorem intMem (y : L2F 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
/-- 证明 ClNonemp {n ∈ v.B | v.intE n = 0}。 -/
theorem integralEqEq_5 : ClNonemp {n ∈ v.B | v.intE n = 0} :=
  v.closedConvex.eval24 (L2Pt.integralEqEq_5 ⟨L2Pt.o, v.intEqZero⟩) ⟨v.isUnitIffEval 0, v.intMem 0, v.intEq ▸ v.intEqZero⟩
end GeoPlace
end APF
end
end

/- P.M98024 -/
section
end

/- P.M28359 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 求出 (E''.h A.mass).fiber p 的等价表达式。 -/
theorem AGG.eEqMass (A : AGG) {k} (E E' E'' : BinFm.Data A.M k) (I I' : Finset MAI) (hI : Disjoint I I')
    (h : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (APF.RMA.box ((E.h A.mass).fiber p) ((E'.h A.mass).fiber p)) :=
  BinFm.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp
end APF
end
end

/- P.M50673 -/
section
open scoped ENNReal
noncomputable section
namespace APF.EvalNeZero
open SMS SMS.Sub
variable (A : AGG) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
/-- 改写后证明 X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥。 -/
theorem comapSubmodEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot4]
  exact comapSmIff3.2 inf_le_right
/-- 逐步推得 X ⊓ comap t ⊥ = ⊥。 -/
theorem comapSubmodEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmodEqBot_9 A ℓ hq hX).le)
  rw [← e, ← comapEqV]
  exact monotoneSetoid t bot_le
/-- 求出 (A.pl ℓ).T.rel (X.map t) (Y.map t) 的等价表达式。 -/
theorem relEq_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel31 t (comapSubmodEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))
variable [DecidableEq ι]
/-- 改写后证明 p.mulVec 的单射性。 -/
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
/-- 改写后证明和的等式。 -/
theorem relEq_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSMS.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoE p h) (arMemLe p _),
    relEq_60 A ℓ (injectiveMulVec_5 hp) (hSSIdMem _) hY]
/-- 改写后证明左端表达式等于 (padicValInt ℓ q : ℕ)。 -/
theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdMem _) q hq, relEqReal22 _ (Nat.cast_nonneg _)]
  simp
/-- 分情况证明矩阵的等式。 -/
theorem matrixEq_650 {R : Type} [CommRing R] {M : SMS.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (mat76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arAct M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arEqSum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arMemLe _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, evalSm3.2 fun _ => evalSm3.1 hx i, ?_⟩
    funext u
    simp [actE, arAct19, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), evalSm3.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using evalSm3.1 hz ()
      · simpa [hk] using evalSm3.1 hy k
    · have := congrFun e ()
      simp only [actE, arEqEval, arAct19, Pi.smul_apply] at this
      simp [hact, this]
/-- 改写后证明左端表达式等于 (padicValInt ℓ p.det : ℕ)。 -/
theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← hIdL, relEq_35 A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (hSSIdMem _)) (arMemLe b _)]
  refine hdiagDiagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matEqS, MSys.relEqZero2]
  · have hsplit : mat76 ℤ (fun _ : Unit => i) * (mat76 ℤ fun _ : Unit => i).transpose = 1 :=
      matEqOne21 (Function.injective_of_subsingleton _)
    rw [matrixEq_650, MSys.rel_inf, ← MSys.rel6, powEqObj hsplit, relEqPadicValInt_2 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [powEqObj hinv, MSys.relEqZero2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'
end APF.EvalNeZero
end
end

/- P.M78089 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {y z : A.M.F}
/-- 用归纳法证明关于I的断言。 -/
theorem atTopSubmodSystem {S : A.M.Sub ι} (h : A.StepGen S) :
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
/-- 证明与I有关的存在性结论。 -/
theorem IsFinGenerated.exElimInrSr (h : A.IsFinGenerated y) :
    ∃ I : Finset MAI, ∀ I' ⊇ I, ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MAI in atTop, ∀ S ∈ Set.range y.step, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => atTopSubmodSystem (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
/-- 求出 A.reduceFil P (y.discretize δ θ hδ) 的等价表达式。 -/
theorem resEq_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFil P (y.discretize δ θ hδ) = (A.reduceFil P y).discretize δ θ hδ := rfl
/-- 逐点验证 A.reduceFil P (A.F x) = (A.res P).F x。 -/
theorem resEq_18 {x : PathP MAI} (h : x.FSF) : A.reduceFil P (A.F x) = (A.res P).F x :=
  L2F.ext (funext fun a => A.red_step_F P x a h)
/-- 证明 (A.reduceFil P y).rankMes = y.rankMes。 -/
theorem resEq_20 (y : A.M.F) : (A.reduceFil P y).rankMes = y.rankMes := L2F.stepIdEq _ _ _ y
end AGG
end APF
end
end

/- P.M69642 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable (A : AGG)
variable {A}
end AGG
/-- 要求 A.IsFinGenerated (y J) 等条件。 -/
def AGG.SmSmH2 (A : AGG) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (c * lam J)
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι κ : Type} [Fintype ι] [Fintype κ]
variable (C : ℝ)
/-- 将 𝔏、v 等组织成一组数据。 -/
structure UltrafilterLamPlaceClsData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CRL 𝔏]
  v : GeoPlace 𝔏
  cls : (ℕ → A.M.F) → L2F 𝔏
  mv : (ℕ → renamingGroup MAI) →* (v.T.toLatSys.X ≃ᵢ v.T.toLatSys.X)
  subsemiringDepMemOfEqOfMemMem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  hIntegralEqEq : ∀ g n, v.intE (mv g n) = v.intE n
  oEq : ∀ g, mv g L2Pt.o = L2Pt.o
  tendstoGtMatrix_4 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (cPair (cls y) (cls z)))
  tendstoGtLam_10 : ∀ c y, A.SmSmH2 lam c y → Tendsto (fun J => (y J).mom1 / lam J) 𝒰 (𝓝 (cls y).mom1)
  idealInclusionEq_7 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z → cls (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (cls y) (cls z))
  tendstoGtDist_4 : ∀ c y z (ξ : ℝ≥0), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artinLSeriesEq : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y →
    v.isUnitIffEval (cls fun J => A.toGsGeo.actFil (g J) (y J)) = mv g (v.isUnitIffEval (cls y))
  sumCongrEq : ∀ c y (g : ℕ → renamingGroup MAI) n, A.SmSmH2 lam c y →
    v.b (cls fun J => A.toGsGeo.actFil (g J) (y J)) (mv g n) = v.b (cls y) n
  naturalAux_18 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (R' J) ∧ BinFm.IntStep (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logBd16 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.isUnitIffEval (ξ • cls z))))
  lamAux_30 : ∀ c y z (κ : ℝ), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.intE n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (APF.RMA.box (cls y) (cls z)) n
/-- 以 T 定义此量。 -/
private abbrev fieldProjectionType69642 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType69642 实例。 -/
instance fieldProjection69642Aux1Part0 : fieldProjectionType69642 @UltrafilterLamPlaceClsData.rk := @UltrafilterLamPlaceClsData.rk
end ArakDeg
end APF
end
end

/- P.M50779 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)
open SMS SMS.Sub
section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] [Fintype μ] in
/-- 证明 matZ R (s * t) = matZ R s * matZ R t。 -/
private theorem cast3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
end Cast
/-- 改写后证明 ratIm (s * t) S = ratIm s (ratIm t S)。 -/
private theorem evalNeE (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ratIm (s * t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← Sub.hIdL]
/-- 证明 (A.pl ℓ).T.IsPure (A.realize ℓ S)。 -/
private theorem appE4 (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPurerank ℓ S).1
/-- 证明 A.realize ℓ S ∈ (A.pl ℓ).T.C ι。 -/
private theorem mvPNeIsHom (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appE4 ℓ S).1
/-- 证明 A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι。 -/
private theorem stepLeN (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appE4 ℓ S).2.1
/-- 求出 A.localReal ℓ (p * t) S 的等价表达式。 -/
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : ratIm t S = ⊤) :
    A.localReal ℓ (p * t) S = A.localReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : ratIm (p * t) S = ⊤ := by
    rw [evalNeE, hS]
    exact Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (stepLeN ℓ _)
  unfold ratIm at hS hS'
  rw [localReal, localReal, hS, hS', subE2, ← Sub.hIdL,
    EvalNeZero.relEq_35 A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)) hle, EvalNeZero.relEqPadicValInt A ℓ hp, add_comm]
variable (P : Nat.Primes)
end AGG
end APF
end
end

/- P.M66627 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : AGG} {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 改写后证明左端表达式等于 ENNReal.ofReal (Real.log |(q : ℝ)|)。 -/
theorem logSumEqENNReal (q : ℤ) : logSumA (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]
variable (d : ArakDeg A)
include d
/-- 求出 A.globalDefect (p * t) S 的等价表达式。 -/
theorem mulEqLog_3 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalDefect (p * t) S = A.globalDefect t S + Real.log |(p.det : ℝ)| := by
  rw [primesReal (d.summable _ S hS), primesReal (d.summable t S hS), primesEqSum, funext fun ℓ => mulEqPadicValInt ℓ hp ht,
    logSumE, logSumEqENNReal, ← primesEqSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg39 _)]
/-- 求出 d.intDefect ((A.act.hom g).app ι S) t 的等价表达式。 -/
theorem integralEqEq_20 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℤ) :
    d.intDefect ((A.act.hom g).app ι S) t = d.intDefect S t := by
  have hkerAux : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    rw [SMS.Hom.appE, (A.act.hom g).app_comap, SMS.Hom.appEqBot]
  rw [ArakDeg.intDefect, summEq fun ℓ => act5 ℓ g t S, hkerAux, ratIm, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (subSubmSys t hS), d.act g _ (sub16 _ hS), ArakDeg.intDefect]
/-- 求出 d.intDefect S (p * t) 的等价表达式。 -/
theorem integralEqEq_19 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.intDefect S (p * t) = d.intDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himgAux : ratIm (p * t) S = ratIm t S := by
    rw [evalNeE, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hu)
  have hkerAux : restrictedKernel (p * t) S = restrictedKernel t S := by
    rw [restrictedKernel, cast3, ← comapEqV, comapSmEqBot (Matrix.nonsing_inv_mul _ hu)]
  rw [ArakDeg.intDefect, himgAux, hkerAux, mulEqLog_3 d hS ht hp, ArakDeg.intDefect, add_assoc]
end MatCalculus
end APF
end
end

/- P.M44989 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG MatCalculus
variable {A : AGG} (d : ArakDeg A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}
/-- 求出 d.ratDefect ((A.act.hom g).app ι S) t 的等价表达式。 -/
theorem actEq_9 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect ((A.act.hom g).app ι S) t = d.ratDefect S t := by
  rw [ratDefect, ratDefect, integralEqEq_20 d g hS, ← (A.act.hom g).app_map, A.rank_act]
/-- 求出 d.ratDefect S (p * t) 的等价表达式。 -/
theorem mulEqLog [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.ratDefect S (p * t) = d.ratDefect S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hvAux⟩ := qNeMat t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matZ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [MatCalculus.cast3, hu, hvAux, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdetAux : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matZ, hvAux, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdetAux ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdetAux
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SMS.Sub.hIdL, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.int26 hS (mul_ne_zero hq hq) h, d.int26 hS hq hu,
    integralEqEq_19 d hS ((suppEqStep (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FMS.rankmass, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
end ArakDeg
end APF
end
end

/- P.M53674 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
variable (d : ArakDeg A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 改写后证明有限类型的基数的比较关系。 -/
theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.StepGen X) :
    d.ratDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ lamBinEnt (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqCols d hX, add_comm]
  exact matLeCard d (sub16 _ hX)
/-- 改写后证明矩阵的等式。 -/
theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.StepGen S) (hS' : A.StepGen S') :
    d.ratDefect (dirSp S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqCols d (smsSubmodules hS hS'), swap2, fromEqZero d hS' hS]
/-- 改写后证明左端表达式等于 d.ratDefect S' t'。 -/
theorem fromColsEq (hS : A.StepGen S) (hS' : A.StepGen S') (t' : Matrix κ ι' ℚ) :
    d.ratDefect (dirSp S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.ratDefect S' t' := by
  classical
  have := d.smsEqSub2 (smsSubmodules hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t' ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have hmapAux : (dirSp S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [directSumSubmsId, SMS.Sub.matEqS, sup_eq_right]
    exact comapSmIff3.2 (by rw [comapEqTop]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hkerAux, hmapAux, fromEqZero d hS hS',
    fromEqZero d hS (smsSub6 hS' _), add_zero, zero_add] at this
/-- 用线性估计证明左端表达式等于 d.ratDefect S t。 -/
theorem fromRowsEq_3 (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.ratDefect S t := by
  classical
  have := d.smsEqSub2 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmapAux : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = dirSp (S.map t) ⊥ := aEqB fun y => by
    simp only [specIffTop, dirIffInl, subIff3, arEqElim, arEqZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elimEqX]⟩
  have hzeroA : d.ratDefect (S ⊓ SMS.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.valEqZero62 (smsSub6 hS t) <| le_bot_iff.1 <| comapSmIff3.2 fun x hx => by
      rw [sysActIff, subIff3, arEqElim, arEqZero, subIff3.1 (sysActIff.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzeroA, hmapAux,
    fromColsEqZero_2 d (sub16 t hS) sub21] at this
  linarith
end FromSum
end APF
end
end

/- P.M44771 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 由双向不等式得到有限类型的基数的比较关系。 -/
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := smsSub6 hS' t₂
  have gEqInl : (dirSp S S').map (fromBlocks t₁ t₃ 0 t₂) = dirSp ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨xMemSub _, xMemSub _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ xMemSub _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arAct A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arEqElim2, arEqZero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elimEqX]
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have top : d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← fromRowsEq_3 d (κ' := κ') (smsSubmodules hS hK) (fromCols t₁ t₃)]
    refine d.huSubmSysEq (smsSubmodules hS hK) fun x hx => ?_
    rw [sysActIff, subIff3, arAct8, arEqElim2, arEqElim, arAct6, arEqZero, arEqZero,
      subIff3.1 (sysActIff.1 (dirIffInl.1 hx).2.2), add_zero, sub_self]
  have mul := d.smsEqSub2 (smsSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matEqSubmSys hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := fromColsLeCard d (smsSub6 (smsSubmodules hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hkerAux, top, gEqInl, fromEqZero d sub24 sub24, fromColsEq d hS hS'] at mul
  linarith
end FromSum
end APF
end
end

/- P.M07929 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 由双向不等式得到左端表达式等于 ⨅ s : Finset β, Φ (s.sup f)。 -/
theorem supEq_10 {α β L C : Type*} [SemilatticeSup L] [OrderBot L] [CompleteLattice C] (Φ : L → C)
    (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  obtain ⟨e', heAux⟩ := he.hasRightInverse
  refine le_antisymm (le_iInf fun s => iInf_le_of_le (s.image e') (le_of_eq ?_))
    (le_iInf fun s => iInf_le_of_le (s.image e) (le_of_eq ?_))
  · simp only [Finset.sup_image, Function.comp_def, heAux _]
  · simp only [Finset.sup_image, Function.comp_def]
variable {L : Type} [CRL L] {y z : L2F L} {δ R R' : ℝ}
/-- 求出 (APF.RMA.box y' z').step c 的等价表达式。 -/
theorem L2F.stepEq_34 {y' z' : L2F L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : (APF.RMA.box y' z').step c = (APF.RMA.box y z).step (θ c) := by
  rw [L2F.stepEqIcc, L2F.stepEqIcc]
  refine θ.surjective.iInf_congr θ fun c' => ?_
  simp only [Set.mem_Iio, θ.lt_iff_lt, hy, hz, h]
  exact iInf_congr fun _ => (hφ.iSup_comp fun a => y.step a ⊓ z.step (θ c' - a)).symm
namespace StepLog
/-- 改写后证明 StepLog (0 : L2F L) 1 0。 -/
theorem aevalIff : StepLog (0 : L2F L) 1 0 := by
  refine ⟨fun a => ?_, by simp [L2F.stepEqBot], fun a ha => by simp [L2F.stepEqBot, ha]⟩
  have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  simp [L2F.stepEqBot, this]
end StepLog
end APF
end
end

/- P.M83421 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} (G : SASupp M ι)
section shift
variable {f : M.toSMS.saEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h
end shift
/-- 用积定义 sm89。 -/
def sm89 (e' e : M.toSMS.saEnd) : Submodule K M.toSMS.saEnd :=
  { carrier := {f | e' * f * e = 0}
  , add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
    zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
    smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero] }
/-- 证明 f ∈ sm89 e' e ↔ e' * f * e = 0。 -/
theorem submodIffMul_2 {e' e f : M.toSMS.saEnd} : f ∈ sm89 e' e ↔ e' * f * e = 0 := .rfl
end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M38995 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CSys
variable {T : CSys} {A B n : T.Sub Unit}
/-- 证明 T.rel A B ≠ ∞。 -/
theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.relBd2 A _ B)
/-- 证明 A = B。 -/
theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvAux : T.toLatSys.logIdx B ≤ T.toLatSys.logIdx A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictGtInt Unit lt).not_ge hvAux)
/-- 由双向不等式得到 A ≤ B。 -/
theorem aLeB3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg
/-- 逐步推得 (T.rel (T.scale (-ε) n) n).toReal = ε。 -/
theorem relEq_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sId hC).ge.trans (subNonnegLe (by linarith) hC)
  have := comapNeEqInt (hSTendstoMem (-ε) hn) hn
  rw [comapNe, T.rel_eq_zero_of_le le, intE6 _ hn] at this
  simpa using this
/-- 逐步推得 A ≤ n。 -/
theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε =>
    (T.relBd2 A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => relDistinct_21 (hSTendstoMem (-ε) hn) hn
  exact aLeB3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relEq_78 hn hε.le).le
/-- 逐步推得 T.BddDegA (T.scale t n) (φ + |t|)。 -/
theorem BddDegA.rkEqSm {φ : ℝ} (h : T.BddDegA n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.BddDegA (T.scale t n) (φ + |t|) := by
  have ho := fun s => T.scaleC s _ (lubMem (T := T))
  constructor
  · refine (subNonnegLe (show t + φ ≤ _ by linarith [le_abs_self t]) lubMem).trans ?_
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t (ho _) hn).2 h.1
  · refine le_trans ?_ (subNonnegLe (show _ ≤ t + -φ by linarith [neg_abs_le t]) lubMem)
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t hn (ho _)).2 h.2
end CSys
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {y : L2F 𝔏} {R φ δ : ℝ}
/-- 逐步推得 (v.realizeFiltration y).pt.1 ≤ n。 -/
theorem grpOverBound_3 (hy : y.LowS R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine CSys.aLeB3 (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  have le : (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.isLUB_realizeFilt _ (hy.rangeInlBound_2 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((CSys.monotoneA _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2F.stepBoundAux_7 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.relBd2 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitzWith5.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration _).pt.2) h₁).trans
    ((CSys.relLeDist2 _ _).trans (h₂.trans h₃))
/-- 给出 |v.b y n - v.b y' n| 的上界。 -/
theorem distSubSelf (y y' : L2F 𝔏) {n} (h0 : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o h0 v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y y') dist_nonneg)
/-- 给出 |v.b y n - v.b y n'| 的上界。 -/
theorem distH0 (y : L2F 𝔏) {n n'} (h0 : v.intE n = 0) (h0Aux : v.intE n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.natAbsEqMul 0 0 0 n
  have h := (v.intgIdL y 0).2.2.2.2 n n' h0 h0Aux
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y 0) dist_nonneg)
/-- 改写后证明 v.T.limTop2 (v.realize ⊥) n.pt.1 = 0。 -/
theorem grpOverEqZero_3 (n : v.T.toLatSys.X) : v.T.limTop2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 v.T.limTop2 (v.realize ⊤) n.pt.1 = 0。 -/
theorem grpOverEqZero_4 {n : v.T.toLatSys.X} (h0 : v.intE n = 0) : v.T.limTop2 (v.realize ⊤) n.pt.1 = 0 := by
  have := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at this
  have htop : v.realize ⊤ = v.T.o :=
    CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
  rw [htop, this]
  exact mul_eq_zero_of_right _ h0
/-- 以 φ * (val S' - val S) 为上界。 -/
theorem grpOverClosed {n : v.T.toLatSys.X} (hb : v.T.BddDegA n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limTop2 (v.realize S') n.pt.1 - v.T.limTop2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rank_realize, ← v.rank_realize]
  exact CSys.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb
/-- 以 δ * (2 * dist n L2Pt.o + φ) 为上界。 -/
theorem iocGrpOver (hy : y.LowS R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatSys.X} (h0 : v.intE n = 0)
    (hb : v.T.BddDegA n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Pt.o + φ) := by
  have h₁ := v.distSubSelf y (y.discretize δ 0 hδ) h0
  have h₂ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.grpOver2 _ (hy.rangeInlBound_2 hδ) n h0, hy.inlBoundEqIoc hδ (fun S => v.T.limTop2 (v.realize S) n.pt.1)
    (v.grpOverEqZero_3 n) (v.grpOverEqZero_4 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤ φ := by
    have rangeEqSub := iocEqAdd (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at rangeEqSub
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.grpOverClosed hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (RLat.strictMonotoneLe (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, rangeEqSub]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CRL.leTopNonnegLe (y.step ((-K + 1 : ℤ) * δ)), CRL.padicNonneg (y.step ((K + 1 : ℤ) * δ)),
            v.totalRank_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := L2Pt.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end GeoPlace
end APF
end
end

/- P.M67268 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ : Type}
namespace ExpDep
end ExpDep
/-- 给出 H (pairV Z Z') - H Z' 的上界。 -/
theorem subLeBinEntropy {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pairV Z Z') - H Z' ≤ Real.binEntropy (eventProb fun ω => Z ω ≠ Z' ω) + (eventProb fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h h'
  have binBd := ContDifferentiable.binBd4 (fun x : ExpDep.SzCarrier2 I => Z (extendZero I x)) (fun x => Z' (extendZero I x)) id h.finFldRange.toFinset
    fun x => by simp
  have log : Real.log h.finFldRange.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finFldRange ▸ hN))
  rw [ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI'),
    ExpDep.szCarrier2 (ExpDep.dependsOn9 hI hI') fun x => x.1 ≠ x.2]
  exact binBd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ContDifferentiable.valNonneg6 _)))
end APF.ResGeo
end
end
