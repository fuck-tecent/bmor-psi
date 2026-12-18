import Conjectures.Goldbach.AlreadRationalRadical.WeightedCoefficientSupport
import Conjectures.Goldbach.AlreadRationalRadical.LocalRankDefects
import Conjectures.Goldbach.AlreadRationalRadical.BooleanAdditionMaps
import Conjectures.Goldbach.AlreadRationalRadical.HomogeneousPlanarValues

/-! 用指示函数选取满足坐标约束的项，比较重新分组和翻转前后的加权表达式。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType74 {T:Sort*} (_:T):= T

/- P.M07929 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 逐项，把积分化为积 -/
theorem intEqSum2 {δ:ℝ} (hδ:0 < δ) (f:ℤ → ℝ) (s:Finset ℤ) (hf: ∀ i ∉ s,f i = 0) :
    ∫ a:ℝ,f ⌈a/δ⌉ = δ * ∑ i ∈ s,f i:= by
  have hcell: ∀ (a:ℝ) (i:ℤ),a ∈ Set.Ioc ((i-1)*δ) (i*δ) ↔ ⌈a/δ⌉ = i:= fun a i => by
    rw [Int.ceil_eq_iff,lt_div_iff₀ hδ,div_le_iff₀ hδ,Set.mem_Ioc]
  have hsum: ∀ a:ℝ,f ⌈a/δ⌉ = ∑ i ∈ s,(Set.Ioc ((i-1)*δ) (i*δ)).indicator (fun _ => f i) a:= fun a => by
    classical
    simp only [Set.indicator_apply,hcell,Finset.sum_ite_eq]
    split_ifs with h
    exacts [rfl,hf _ h]
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const measure_Ioc_lt_top.ne),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (by nlinarith),smul_eq_mul]
  ring
variable {L:Type} [CRL L] {y z:L2F L} {δ R R':ℝ}
namespace StepLog
/-- 比较step第1个输入 -/
theorem coneE11 (hy:StepLog y δ R) (a:ℝ):y.step a = y.step ((⌈a/δ⌉ : ℤ)*δ):= by rw [mul_comm]; exact hy.1 a
/-- 由le_ceil_iff推得stepEqTop3 -/
theorem stepEqTop3 (hδ:0 < δ) (hy:StepLog y δ R) {r:ℕ} (hr: ⌊R/δ⌋₊ ≤ r) :
    NumRk10.AntiTopInfLeRightLe r (fun j:ℤ => y.step (j*δ)) ∧ y.step ((-r:ℤ)*δ) = ⊤ := by
  have hanti:Antitone fun j:ℤ => y.step (j*δ):= fun i j h =>
    y.anti (mul_le_mul_of_nonneg_right (Int.cast_le.2 h) hδ.le)
  have hlt:R/δ < r+1:= (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hr)
  have htop:y.step ((-r:ℤ)*δ) = ⊤ := by
    refine top_le_iff.1 (hy.2.1.ge.trans ((hy.coneE11 _).le.trans (hanti ?_)))
    rw [Int.le_ceil_iff,neg_div]
    push_cast
    linarith
  refine ⟨⟨hanti,fun j => le_top.trans htop.ge,fun j hj => hy.2.2 _ ?_⟩,htop⟩
  have:(r:ℝ)+1 ≤ j:= by exact_mod_cast hj
  exact (div_lt_iff₀ hδ).1 (hlt.trans_le this)
/-- 算术度数中交的上界 -/
theorem stepBd11 (hδ:0 < δ) (hy:StepLog y δ R) (c a:ℝ):y.step a ⊓ z.step (c-a) ≤
    y.step ((⌈a/δ⌉ : ℤ)*δ) ⊓ z.step (c-(⌈a/δ⌉ : ℤ)*δ) :=
  inf_le_inf (hy.coneE11 a).le (z.anti (sub_le_sub_left ((div_le_iff₀ hδ).1 (Int.le_ceil _)) c))
/-- 比较step第1个输入 -/
theorem step27 (hδ:0 < δ) (hz:StepLog z δ R') (c:ℝ) (j:ℤ) :
    z.step (c-j*δ) = z.step ((⌈c/δ⌉ - j:ℤ)*δ):= by
  rw [hz.coneE11,sub_div,mul_div_cancel_right₀ _ hδ.ne',Int.ceil_sub_intCast]
/-- 把阶梯值化为NumRk10.conv -/
theorem stepEqConv (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R') (c:ℝ):(APF.RMA.box y z).step c =
    NumRk10.conv ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) ⌈c/δ⌉ := by
  have hZImpl:= (hz.stepEqTop3 hδ le_rfl).1.anti
  have hsup: ∀ c', ⨆ a,y.step a ⊓ z.step (c'-a) =
      NumRk10.conv ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) ⌈c'/δ⌉ := fun c' => by
    refine le_antisymm (iSup_le fun a => (hy.stepBd11 hδ c' a).trans ?_) (Finset.sup_le fun j _ => ?_)
    · rw [hz.step27 hδ]
      exact NumRk10.subLeConv (hy.stepEqTop3 hδ le_rfl).1 hZImpl _ _
    · exact le_iSup_of_le (j*δ) (by rw [hz.step27 hδ])
  rw [L2F.stepEqIcc]
  simp only [hsup]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => Finset.sup_mono_fun fun j _ => inf_le_inf_left _ (hZImpl ?_))
  · obtain ⟨c',h₁,h₂⟩:= exists_between ((lt_div_iff₀ hδ).1 (Int.ceil_eq_iff.1 (rfl: ⌈c/δ⌉ = _)).1)
    have: ⌈c'/δ⌉ = ⌈c/δ⌉ := Int.ceil_eq_iff.2
      ⟨(lt_div_iff₀ hδ).2 h₁,(div_le_div_of_nonneg_right h₂.le hδ.le).trans (Int.le_ceil _)⟩
    exact iInf₂_le_of_le c' h₂ (by rw [this])
  · exact sub_le_sub_right (Int.ceil_mono (div_le_div_of_nonneg_right (le_of_lt hc') hδ.le)) j
end StepLog
/-- 选取q控制乘2的积 -/
theorem mulLeLog {x:ℝ} (hx:1 ≤ x) :
    ∃ q:ℕ,2 * ⌊x⌋₊ ≤ 2^q ∧ (2:ℝ)^q*(q+1) ≤ 24*x*Real.log (2*x):= by
  have hr:1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  obtain ⟨p,hp,hp'⟩: ∃ p,2^p ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < 2^(p+1) :=
    ⟨_,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self one_lt_two _⟩
  refine ⟨p+2,by rw [pow_succ] at hp' ⊢; omega, ?_⟩
  have h₁:(2:ℝ)^p ≤ x:= le_trans (by exact_mod_cast hp) (Nat.floor_le (by linarith))
  have h₂:(p+1:ℝ)*Real.log 2 ≤ Real.log (2*x):= by
    have:= Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₁ zero_le_two)
    rwa [← pow_succ',Real.log_pow,Nat.cast_succ] at this
  have h₃:(p+3:ℝ) ≤ 6*Real.log (2*x):= by
    have:= Real.log_two_gt_d9
    nlinarith [(Nat.cast_nonneg p:(0:ℝ) ≤ p)]
  calc (2:ℝ)^(p+2)*((p+2:ℕ)+1) = 4*(2^p*(p+3)):= by push_cast; ring
    _ ≤ 4*(x*(6*Real.log (2*x))):= by gcongr
    _ = _:= by ring
end APF
end
end

/- P.M73340 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 用BinFm.IntStep刻画StepLog -/
theorem suppMonomialIff {K:Type} [Field K] {M:FMS.{0} K} {y:M.F} {R:ℕ} :
    StepLog y 1 R ↔ BinFm.IntStep y R:= by
  simp only [StepLog,BinFm.IntStep,div_one,one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _),fun h' a ha => ?_⟩
  have:(R:ℤ)+1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
/-- 线性组合传递StepLog条件 -/
theorem StepLog.box {L:Type} [CRL L] {y z:L2F L} {δ R R':ℝ} (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R') :
    StepLog (APF.RMA.box y z) δ (R+R'):= by
  refine ⟨fun a => ?_, ?_,fun a ha => ?_⟩
  · rw [hy.stepEqConv hδ hz,hy.stepEqConv hδ hz,mul_div_cancel_left₀ _ hδ.ne',Int.ceil_intCast]
  · rw [L2F.stepEqIcc]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c,h₁,h₂⟩:= exists_between ha
    rw [L2F.stepEqIcc]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
/-- 把阶梯值化为交 -/
theorem StepLog.stepEqIcc {L:Type} [CRL L] {y z:L2F L} {δ R:ℝ} (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (i:ℤ):(APF.RMA.box y z).step (i*δ) =
      (Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).sup fun j => y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ):= by
  rw [hy.stepEqConv hδ hz,mul_div_cancel_right₀ _ hδ.ne',Int.ceil_intCast,NumRk10.conv]
/-- 把积分化为积 -/
theorem StepLog.stepEqIoc {L:Type} [CRL L] {y:L2F L} {δ R:ℝ} (hδ:0 < δ) (hy:StepLog y δ R) (χ:L → ℝ)
    (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) {r:ℕ} (hr:R ≤ r*δ) :
    ∫ a,χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r:ℤ)) r,χ (y.step (i*δ)):= by
  obtain ⟨hY,htop⟩:= hy.stepEqTop3 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← intEqSum2 hδ (fun i => χ (y.step (i*δ))) _ fun i hi => ?_]
  · simp only [← hy.coneE11]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))),h₁]
    · rw [hY.bot i (not_le.1 h),h₀]
namespace AGG
variable {A:AGG} (ℓ:Nat.Primes) {y z:A.M.F} {δ R:ℝ}
/-- 推出0≤A.scalarIm ℓ y z -/
theorem scalarNonneg (y z:A.M.F):0 ≤ A.scalarIm ℓ y z:= integral_nonneg fun _ => ENNReal.toReal_nonneg
/-- 用下确界定义relOver9 -/
private def relOver9 (y z:A.M.F) (c:ℝ):ℝ≥0∞ :=
  ⨅ s:Finset ℝ,(A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c-a)))
/-- 将A.scalarIm展开为积分 -/
private theorem scalarEqReal (y z:A.M.F):A.scalarIm ℓ y z = ∫ c,(relOver9 ℓ y z c).toReal:= rfl
/-- 把relOver9化为adjTop -/
private theorem conv2 (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R) (c:ℝ):relOver9 ℓ y z c =
    (convA ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) ⌈c/δ⌉).adjTop ℓ:= by
  classical
  rw [relOver9,InrInlH3.adjTop,convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).image fun j:ℤ => j*δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc,Finset.sup_image,Function.comp_def,hz.step27 hδ,le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ,comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
/-- 由单调性，将A.scalarIm化为积 -/
private theorem scalarEqIoc2 (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R/δ⌋₊ : ℤ)) (2 * ⌊R/δ⌋₊),
      ((convA ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) i).adjTop ℓ).toReal:= by
  obtain ⟨hY,hy'⟩:= hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl,hz'⟩:= hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal,conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).adjTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R/δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE,NumRk10.convEqBot hZImpl (not_le.1 h),subEqBot]
    exact bot_le
/-- 把adjTop化为T -/
private theorem convEqRel (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R) (i:ℤ) :
    (convA ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) i).adjTop ℓ =
      (A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step (i*δ))) ((Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).sup fun j =>
        A.realize ℓ (y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ))):= by
  rw [InrInlH3.adjTop,convE,convEqIcc,hy.stepEqIcc hδ hz,NumRk10.conv]
/-- 将A.scalarIm化为积 -/
theorem scalarEqIoc (hδ:0 < δ) (hy:StepLog y δ R) (hz:StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R/δ⌋₊ : ℤ)) (2 * ⌊R/δ⌋₊),
      ((A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step (i*δ)))
        ((Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).sup fun j =>
          A.realize ℓ (y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ)))).toReal:= by
  simp only [scalarEqIoc2 ℓ hδ hy hz,convEqRel ℓ hδ hy hz]
end AGG
namespace ArakDeg
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F} {δ R:ℝ}
include d
open AGG
/-- 构造convGtStep的见证 -/
private theorem convGtStep (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (i:ℤ) :
    (convA ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) i).ValH :=
  convVal d (fun _ => ⟨xEqZero.2 _,sr8.2 _⟩) i
/-- 改写证A.scalarIm的和式公式 -/
private theorem hasGtIm (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    {w:Nat.Primes → ℝ} {c:ℝ} (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ) :
    HasSum (fun ℓ => w ℓ*A.scalarIm ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R/δ⌋₊ : ℤ)) (2 * ⌊R/δ⌋₊), ∑' ℓ,w ℓ *
      ((convA ⌊R/δ⌋₊ (fun j => y.step (j*δ)) (fun j => z.step (j*δ)) i).adjTop ℓ).toReal):= by
  refine ((hasSum_sum fun i _ => ((d.convGtStep xEqZero sr8 i).fin.summGtToReal hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [scalarEqIoc2 ℓ hδ hy hz,mul_left_comm,Finset.mul_sum _ _ (w ℓ)]
/-- 算术度数中T与∞不等 -/
theorem relNe13 (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (ℓ:Nat.Primes) (i:ℤ):(A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step (i*δ)))
      ((Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).sup fun j =>
        A.realize ℓ (y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ))) ≠ ∞ :=
  convEqRel ℓ hδ hy hz i ▸ (d.convGtStep xEqZero sr8 i).fin.comapTop ℓ
/-- 改写证函数可求和 -/
theorem summGtLog2 (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R) :
    Summable fun ℓ:Nat.Primes => Real.log ℓ*A.scalarIm ℓ y z :=
  (d.hasGtIm hδ xEqZero sr8 hy hz (c:= 1) fun ℓ => by
    rw [one_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]).summable
/-- 清分母证δ对和的封闭性 -/
theorem toRHEqRank (hδ:0 < δ) (hR:δ ≤ R) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (χ:A.M.Sub Unit → ℝ) (h₀:χ ⊥ = 0) (w:Nat.Primes → ℝ) (c:ℝ) (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ)
    (e:ℝ) (he:0 ≤ e) (hχ: ∀ S S',A.StepGen S → A.StepGen S' →
      χ S+χ S' + ∑' ℓ,w ℓ*A.locJoinDefect ℓ S S'-e ≤ χ (S ⊔ S')+χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊, (χ (y.step (i*δ))+χ (z.step (i*δ))) +
        ∑' ℓ,w ℓ*A.scalarIm ℓ y z-24*R*Real.log (2*R/δ)*e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R/δ⌋₊ : ℤ)) (2 * ⌊R/δ⌋₊),χ ((APF.RMA.box y z).step (i*δ)):= by
  obtain ⟨hY,hy'⟩:= hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl,hz'⟩:= hz.stepEqTop3 hδ le_rfl
  obtain ⟨q,hq,hcountA⟩:= mulLeLog ((one_le_div hδ).2 hR)
  have hDistEqHcover:= iocBd2 d hY hZImpl hq (hy'.trans hz'.symm) (fun _ => ⟨xEqZero.2 _,sr8.2 _⟩) χ h₀ hw hχ
  have hmgAux:δ*(2^q*(q+1)*e) ≤ 24*R*Real.log (2*R/δ)*e:= by
    calc δ*(2^q*(q+1)*e) ≤ δ*(24*(R/δ)*Real.log (2*(R/δ))*e):= by gcongr
      _ = _:= by rw [mul_div_assoc 2]; field_simp
  have:= mul_le_mul_of_nonneg_left hDistEqHcover hδ.le
  simp only [(d.hasGtIm hδ xEqZero sr8 hy hz hw).tsum_eq,hy.stepEqIcc hδ hz]
  simp only [NumRk10.conv,mul_sub,mul_add] at this
  linarith
end ArakDeg
end APF
end
end

/- P.M88990 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace StepLog
variable {L:Type} [CRL L] {y:L2F L} {δ R R':ℝ}
/-- 算术度数中有y.LowS R -/
theorem exComputableCase (hy:StepLog y δ R):y.LowS R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha),hy.2.2⟩
/-- 算术度数中有StepLog y δ R -/
theorem lowLeRfl (h: ∀ a,y.step a = y.step (δ * ⌈a/δ⌉)) (hR:y.LowS R):StepLog y δ R :=
  ⟨h,hR.low _ le_rfl,hR.high⟩
/-- 算术度数中有StepLog y δ R' -/
theorem lowNegLeNeg (hy:StepLog y δ R) (h:R ≤ R'):StepLog y δ R' :=
  ⟨hy.1,hy.exComputableCase.low _ (neg_le_neg h),fun a ha => hy.2.2 a (h.trans_lt ha)⟩
/-- 推出StepLog y δ (⌊R/δ⌋₊*δ) -/
theorem leGtNegDiv (hδ:0 < δ) (hy:StepLog y δ R):StepLog y δ (⌊R/δ⌋₊ * δ):= by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_,fun a ha => ?_⟩
    · rw [← hy.2.1,hy.1 (-R),neg_div,Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁:((⌊R/δ⌋₊ : ℤ):ℝ) < a/δ:= by rwa [lt_div_iff₀ hδ]
      have h₂:((⌊R/δ⌋₊ : ℤ):ℝ)+1 ≤ ⌈a/δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃:= Nat.lt_floor_add_one (R/δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.lowNegLeNeg (hR.le.trans (by positivity))
/-- 由单调性得(range y.step).Finite -/
theorem finFldRange (hδ:0 < δ) (hy:StepLog y δ R):(range y.step).Finite:= by
  refine (((finite_Icc ⌈-R/δ⌉ ⌈R/δ⌉).image fun k:ℤ => y.step (δ*k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a,rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.exComputableCase.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a/δ⌉, ⟨Int.ceil_mono ?_,Int.ceil_mono ?_⟩,(hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]
/-- 用aEqBot2推出StepLog -/
theorem isoOfDistEq {L':Type} [CRL L'] (f:L →o L') (hvAux) (ht) (hy:StepLog y δ R) :
    StepLog (L2F.mapRank f hvAux ht y) δ R:= by
  refine ⟨fun a => congrArg f (hy.1 a),(congrArg f hy.2.1).trans ht,fun a ha => ?_⟩
  rw [L2F.stepE2,hy.2.2 a ha]
  exact CRL.aEqBot2 (by rw [hvAux,CRL.val_bot])
end StepLog
namespace L2F
variable {L:Type} [CRL L] {y:L2F L} {δ R:ℝ}
/-- 构造StepLog所需见证 -/
theorem inlAbs (hδ:0 < δ) (hR:y.LowS R) {θ:ℝ} (hθ:θ ∈ Ico 0 δ) :
    StepLog ((y.discretize δ θ hδ).shift (-θ)) δ (R+2*δ):= by
  have step: ∀ a,((y.discretize δ θ hδ).shift (-θ)).step a = y.step (θ+δ * ⌈a/δ⌉):= fun a => by simp
  refine .lowLeRfl (fun a => ?_) ⟨fun a ha => ?_,fun a ha => ?_⟩
  · rw [step,step,mul_div_cancel_left₀ _ hδ.ne',Int.ceil_intCast]
  · have:= Int.ceil_lt_add_one (a/δ)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have:= Int.le_ceil (a/δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))
/-- 选取θ满足有界条件 -/
theorem inlBdLeStep (hy:(range y.step).Finite) (hδ:0 < δ) (χ:L → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0)
    (hχ: ∀ a,0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a,χ ((y.discretize δ θ hδ).step a) ≤ ∫ a,χ (y.step a):= by
  obtain ⟨R,hR⟩:= exHxStep hy
  obtain ⟨r,hr⟩:= exists_nat_ge ((R+2*δ)/δ)
  rw [div_le_iff₀ hδ] at hr
  set g:ℝ → ℝ:= fun u => χ (y.step (δ*u)) with hg
  have int:Integrable g:= (intgGtStep3 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G:ℝ → ℝ:= fun u => ∑ i ∈ Finset.Ioc (-(r:ℤ)) r,g (u+i) with hG
  have hIntegrableOnEqInt: ∀ i:ℤ,IntegrableOn (fun u => g (u+i)) (Ico 0 1):= fun i => (int.comp_add_right i).integrableOn
  have mean: ∫ u in Ico 0 1,G u ≤ ∫ u,g u:= by
    rw [hG,integral_finsetSum _ fun i _ => hIntegrableOnEqInt i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u,hu,le⟩:= exists_le_setAverage (μ:= volume) (s:= Ico (0:ℝ) 1) (f:= G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => hIntegrableOnEqInt i)
  have hθ:δ*u ∈ Ico 0 δ:= ⟨mul_nonneg hδ.le hu.1,mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ*u,hθ, ?_⟩
  have sum:= (inlAbs hδ hR hθ).stepEqIoc hδ χ h₀ h₁ hr
  have fueterPolyaConjectureStatement:δ * ∫ u,g u = ∫ a,χ (y.step a):= by
    rw [hg,Measure.integral_comp_mul_left (fun a => χ (y.step a)),abs_of_pos (inv_pos.2 hδ),smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [natAbsEqStep] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.discretize δ (δ*u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← fueterPolyaConjectureStatement]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg,hδ.ne',mul_add]
end L2F
namespace ArakDeg
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F} {δ R:ℝ}
include d
/-- 由stepEqIoc推得stepBd10 -/
theorem stepBd10 (hδ:0 < δ) (hR:δ ≤ R) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R)
    (hz:StepLog z δ R) (χ:A.M.Sub Unit → ℝ) (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) (w:Nat.Primes → ℝ) (c:ℝ)
    (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ) (e:ℝ) (he:0 ≤ e) (hχ: ∀ S S',A.StepGen S → A.StepGen S' →
      χ S+χ S' + ∑' ℓ,w ℓ*A.locJoinDefect ℓ S S'-e ≤ χ (S ⊔ S')+χ (S ⊓ S')) :
    (∫ a,χ (y.step a))+(∫ a,χ (z.step a)) + ∑' ℓ,w ℓ*A.scalarIm ℓ y z-24*R*Real.log (2*R/δ)*e ≤
      ∫ a,χ ((APF.RMA.box y z).step a):= by
  have h:= d.toRHEqRank hδ hR xEqZero sr8 hy hz χ h₀ w c hw e he hχ
  have hy':= hy.leGtNegDiv hδ
  have hz':= hz.leGtNegDiv hδ
  rw [hy'.stepEqIoc hδ χ h₀ h₁ le_rfl,hz'.stepEqIoc hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').stepEqIoc hδ χ h₀ h₁ (r:= 2 * ⌊R/δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h
end ArakDeg
end APF
end
end

/- P.M86432 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 改写得matZ R s*matZ R t=1 -/
theorem mulEqOne56 {ι κ:Type} [Fintype κ] [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ}
    (R:Type) [CommRing R] (h:s*t = 1):matZ R s*matZ R t = 1:= by
  have:= Matrix.map_mul (L:= s) (M:= t) (f:= Int.castRingHom R)
  rw [h,Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm
/-- 将matZ值化为reindexMat R e -/
theorem applyCastEq {ι κ:Type} (R:Type) [CommRing R] (e:ι ≃ κ):matZ R (reindexMat ℤ e) = reindexMat R e:= by
  ext k i
  simp [reindexMat]
/-- 用外延性证积为一 -/
theorem matEqOne36 {ι κ:Type} [Fintype κ] [DecidableEq ι] (e:ι ≃ κ):reindexMat ℤ e.symm*reindexMat ℤ e = 1:= by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexMat,hk.symm]) (by simp)]
  simp [reindexMat,Matrix.one_apply,eq_comm]
/-- 把映射化为上确界 -/
theorem SMS.Sub.smsEqUniv {R:Type} [CommRing R] {M:SMS.{0} R} {J:Type} [Fintype J] (U:J → M.Sub Unit) :
    (SMS.Sub.pi U).map (fun (_:Unit) (_:Unit × J) => (1:R)) = Finset.univ.sup U:= by
  refine (SMS.Sub.sub17 (fun (_:Unit) (_:J) => (1:R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one:(fun _ _ => 1:Matrix Unit Unit R) = 1:= by ext; simp
  exact (congrArg (fun t:Matrix Unit Unit R => (U j).map t) one).trans (SMS.Sub.matEqS _)
namespace AGG
variable {A:AGG} {ι κ:Type} [Fintype ι] [Fintype κ] (ℓ:Nat.Primes)
/-- 改写得restrictedKernel t S=⊥ -/
theorem bot19 [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (S:A.M.Sub ι) :
    restrictedKernel t S = ⊥ := by
  rw [restrictedKernel,SMS.Sub.comapSmEqBot (mulEqOne56 ℚ h),inf_bot_eq]
/-- 改写证A.grpPrimes为零 -/
theorem subEqZero5 (n:A.X ℓ):A.grpPrimes ℓ (⊥ : A.M.Sub ι) n = 0:= by
  rw [grpPrimes,subEqBot,CSys.subEqZero2 n.pt.2]
/-- 改写证A.grpPrimes为零 -/
theorem subEqZero4 {n:A.X ℓ} (hn:(A.pl ℓ).intE n = 0):A.grpPrimes ℓ (⊤ : A.M.Sub ι) n = 0:= by
  rw [grpPrimes,subE2,CSys.card6 n.pt.2, ← GeoPlace.intE,hn,mul_zero]
/-- 将A.grpPrimes化为和 -/
theorem add266 (S:A.M.Sub ι) (S':A.M.Sub κ) (n:A.X ℓ) :
    A.grpPrimes ℓ (dirSp S S') n = A.grpPrimes ℓ S n+A.grpPrimes ℓ S' n:= by
  rw [grpPrimes,dirSp,A.realize_directSum,CSys.dirEqAdd3 (A.isPurerank ℓ S).1 (A.isPurerank ℓ S').1 n.pt.2,grpPrimes,grpPrimes]
/-- 核对ratIm对grpPrimes的影响 -/
theorem evalNe6 [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (S:A.M.Sub ι)
    (n:A.X ℓ):A.grpPrimes ℓ (ratIm t S) n = A.grpPrimes ℓ S n:= by
  rw [grpPrimes,grpOver3 ℓ h,CSys.limEqInfCommEq h (A.isPurerank ℓ S).1 n.pt.2,grpPrimes]
/-- 核对reindexSp对grpPrimes的影响 -/
theorem evalNeEq (e:ι ≃ κ) (S:A.M.Sub ι) (n:A.X ℓ):A.grpPrimes ℓ (reindexSp e S) n = A.grpPrimes ℓ S n:= by
  classical
  rw [← evalNe6 ℓ (matEqOne36 e) S n,ratIm,applyCastEq]
/-- 将A.grpPrimes展开为求和 -/
theorem sum69 (U:ι → A.M.Sub Unit) (n:A.X ℓ):A.grpPrimes ℓ (BinFm.piSp U) n = ∑ j,A.grpPrimes ℓ (U j) n:= by
  revert U
  refine Fintype.induction_empty_option (P:= fun ι _ => ∀ U:ι → A.M.Sub Unit,
    A.grpPrimes ℓ (BinFm.piSp U) n = ∑ j,A.grpPrimes ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let:Fintype α:= .ofEquiv β e.symm
    have h:= evalNeEq ℓ e (BinFm.piSp (U ∘ e)) n
    rw [AnalyticKronecker.sEq2,Function.comp_assoc,e.self_comp_symm,Function.comp_id,ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [AnalyticKronecker.sId2 (BinFm.piSp U) ⊥, subEqZero5,Fintype.sum_empty]
  · have h:= evalNeEq ℓ (Equiv.optionEquivSumPUnit α) (BinFm.piSp U) n
    have e:U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _:Unit => U none:= by
      funext j
      cases j <;> rfl
    rw [AnalyticKronecker.sEq2,e,AnalyticKronecker.elim5,AnalyticKronecker.uId,add266,ih] at h
    rw [← h,Fintype.sum_option,add_comm]
    rfl
/-- 将(A.pl ℓ).b y n展开为积分 -/
theorem stepE5 {y:A.M.F} (hy:(range y.step).Finite) {n:A.X ℓ} (hn:(A.pl ℓ).intE n = 0) :
    (A.pl ℓ).b y n = ∫ a,A.grpPrimes ℓ (y.step a) n:= by
  simp only [(A.pl ℓ).grpOver2 y hy n hn,grpPrimes,A.realize_eq_pl]
/-- 用外延性，把A.localReal化为T -/
theorem matEqRel [DecidableEq ι] (S S':A.M.Sub ι) :
    A.localReal ℓ (Matrix.fromCols (1:Matrix ι ι ℤ) 1) (dirSp S S') =
      (A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S'):= by
  have cast:matZ ℚ (Matrix.fromCols (1:Matrix ι ι ℤ) (1:Matrix ι ι ℤ)) = Matrix.fromCols 1 1:= by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [localReal,dirSp,cast,A.realize_directSum,SMS.Sub.directSumSubmsId,SMS.Sub.matEqS]
/-- 由单调性估计和的上界 -/
theorem addBd86 (d:ArakDeg A) {S S':A.M.Sub ι} (hS:A.StepGen S) (hS':A.StepGen S') (n:A.X ℓ) :
    A.grpPrimes ℓ S n+A.grpPrimes ℓ S' n-A.locJoinDefect ℓ S S' ≤ A.grpPrimes ℓ (S ⊔ S') n+A.grpPrimes ℓ (S ⊓ S') n:= by
  classical
  have fin:= matNe ℓ (d.summable (Matrix.fromCols (1:Matrix ι ι ℤ) 1) _ (smsSubmodules hS hS'))
  rw [matEqRel] at fin
  simp only [grpPrimes,comapMatEq]
  exact CSys.relLeS (A.isPurerank ℓ S).1 (A.isPurerank ℓ S').1 (A.isPurerank ℓ _).1 ((A.realize ℓ).mono.le_map_sup S S') fin n.pt.2
/-- 用T控制M -/
theorem resLeRel (P:Nat.Primes) {J:Type} (s:Finset J) (S:J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.realize P (s.sup S)) (s.sup fun j => A.realize P (S j)):= by
  have h:= (A.map_red_le_and_rel_le P (fun (_:Unit) (_:Unit × s) => (1:ℤ)) (SMS.Sub.pi fun j:s => S j)).2
  have cast: ∀ (R:Type) [CommRing R],
      matZ R (fun (_:Unit) (_:Unit × s) => (1:ℤ)) = fun _ _ => 1:= fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [redEqSubmSys,grpOverEqSubmSys,cast,cast,SMS.Sub.smsEqUniv,SMS.Sub.smsEqUniv,SMS.Sub.smsEqUniv] at h
  simpa only [Finset.univ_eq_attach,Finset.sup_attach s S,Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.realize P (S j)] using h
/-- 推出StepLog (A.reduceFil P y) δ R -/
theorem res11 (P:Nat.Primes) {y:A.M.F} {δ R:ℝ} (hy:StepLog y δ R):StepLog (A.reduceFil P y) δ R :=
  hy.isoOfDistEq _ _ _
end AGG
namespace ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F} {δ R:ℝ}
include d
/-- 用实数值控制RLat.rel -/
theorem relBd59 (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (P:Nat.Primes) (i:ℤ) :
    RLat.rel ((A.reduceFil P (APF.RMA.box y z)).step (i*δ)) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)).step (i*δ)) ≤
      ((A.pl P).T.rel (A.realize P ((APF.RMA.box y z).step (i*δ)))
        ((Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊).sup fun j =>
          A.realize P (y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ)))).toReal:= by
  have fin:= d.relNe13 hδ xEqZero sr8 hy hz P i
  rw [resEqRed,(res11 P hy).stepEqIcc hδ (res11 P hz)]
  rw [hy.stepEqIcc hδ hz] at fin ⊢
  set s:= Finset.Icc (-(⌊R/δ⌋₊ : ℤ)) ⌊R/δ⌋₊
  set S:ℤ → A.M.Sub Unit:= fun j => y.step (j*δ) ⊓ z.step ((i-j:ℤ)*δ)
  have low:(s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (RLat.relBd _ (b:= s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [RLat.rel,inf_eq_right.2 low,FMS.subCardEq,FMS.subCardEq, ← FMS.relEqSub low]
  exact ENNReal.toReal_mono fin (resLeRel P s S)
/-- 以乘2的积约束积分 -/
theorem mesLeIm (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (P:Nat.Primes) :
    ∫ p, |p.1-p.2| ∂ L2F.rankMeas (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ≤ 2*A.scalarIm P y z:= by
  have hw:= res11 P ((hy.leGtNegDiv hδ).box hδ (hz.leGtNegDiv hδ))
  have hw':= (res11 P (hy.leGtNegDiv hδ)).box hδ (res11 P (hz.leGtNegDiv hδ))
  have two:((2 * ⌊R/δ⌋₊ : ℕ):ℝ)*δ = ⌊R/δ⌋₊ * δ + ⌊R/δ⌋₊ * δ:= by push_cast; ring
  rw [L2F.mesEqRel (by simp only [resE2,L2F.addE]),scalarEqIoc P hδ hy hz,
    intEqIoc hδ (r:= 2 * ⌊R/δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RLat.relEqZero (by rw [hw'.exComputableCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.relBd59 hδ xEqZero sr8 hy hz P i
end ArakDeg
end APF
end
end

/- P.M54162 -/
section
open scoped ENNReal
open Polynomial
noncomputable section
namespace APF.PadicPure
open SMS SMS.Sub CSys ClA BinFm AGG
/-- 由monomialRow构造ev -/
abbrev ev (u:ℤ) (e:ℕ):Matrix Unit (Fin e) ℤ:= monomialRow (u,1) e
/-- 取shift为polyMat X n n -/
abbrev shift (n:ℕ):Matrix (Fin n) (Fin n) ℤ:= polyMat X n n
/-- 将ev值化为u^(i:ℕ) -/
theorem dep2 (u:ℤ) {e:ℕ} (k:Unit) (i:Fin e):ev u e k i = u^(i:ℕ):= by simp [monomialRow]
/-- 用幂律求polyMat的值 -/
theorem add216 {R:Type} [CommRing R] {n:ℕ} (r i:Fin n) :
    polyMat (X:R[X]) n n r i = if (r:ℕ) = i+1 then 1 else 0:= by
  rw [polyMat, ← pow_succ',coeff_X_pow]
/-- 把matZ化为monomialRow -/
theorem mat116 (u:ℤ) (e:ℕ):matZ ℚ (ev u e) = monomialRow ((u:ℚ),1) e:= by
  ext k i
  simp [monomialRow]
/-- 将matZ值化为polyMat X n n -/
theorem shift3 (n:ℕ):matZ ℚ (shift n) = polyMat X n n:= by
  ext r i
  simp [add216]
/-- 将matZ值化为trunc ℚ n e -/
theorem trunc2 (n e:ℕ):matZ ℚ (trunc ℤ n e) = trunc ℚ n e:= by
  ext r i
  simp [trunc]
/-- 化简得u∣ev u e k i-ev 0 e k i -/
theorem uDvdSub (u:ℤ) {e:ℕ} (k:Unit) (i:Fin e):u ∣ ev u e k i-ev 0 e k i:= by
  simpa only [dep2,sub_zero] using sub_dvd_pow_sub_pow u 0 i
/-- 用外延性证u^n整除差 -/
private theorem prodDvdEval (u:ℤ) (n m:ℕ) :
    u^n ∣ u^m - ∑ r:Fin n,u^(r:ℕ)*if (r:ℕ) = m then 1 else 0:= by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m,h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e),mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne,mul_zero],sub_zero]
    exact pow_dvd_pow u h
/-- 化简证u^n整除差 -/
theorem powDvdTrunc (u:ℤ) {e:ℕ} (n:ℕ) (k:Unit) (i:Fin e) :
    u^n ∣ ev u e k i-(ev u n*trunc ℤ n e) k i:= by
  simpa only [Matrix.mul_apply,dep2,trunc] using prodDvdEval u n i
/-- 化简证u^n整除差 -/
theorem powDvdMat (u:ℤ) {n:ℕ} (k:Unit) (i:Fin n) :
    u^n ∣ (ev u n*(u • (1:Matrix (Fin n) (Fin n) ℤ)-shift n)) k i-(0:Matrix Unit (Fin n) ℤ) k i:= by
  have:= prodDvdEval u n (i+1)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,dep2,add216,Matrix.zero_apply,
    sub_zero,smul_eq_mul,pow_succ'] using this
/-- 用Z控制映射 -/
theorem univLeZ {R:Type} [CommRing R] {M:SMS.{0} R} {ι:Type} [Fintype ι] (V:ι → M.Sub Unit)
    (c:Matrix Unit ι R) {Z:M.Sub Unit} (h: ∀ j,(V j).map (c () j • (1:Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap (mat76 R fun _:Unit => j)).map c ≤ Z:= by
  rintro _ ⟨x,hx,rfl⟩
  have e:arAct M.W c x = ∑ j,arAct M.W (c () j • (1:Matrix Unit Unit R)) fun _ => x j:= by
    funext k
    simp [arEqSum]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_,comapSmIff4.1 (infIff.1 hx j hj),rfl⟩
/-- 分类时用piSp控制映射 -/
theorem addBd108 {K:Type} [Field K] {M:FMS.{0} K} (U:ℕ → M.Sub Unit) (n i:ℕ) :
    (piSp fun j:Fin n => U (j+(i+1))).map (polyMat X n n) ≤ piSp fun j:Fin n => U (j+i):= by
  rintro _ ⟨x,hx,rfl⟩
  refine (iffEquiv _ _).2 fun r => ?_
  have e:(fun _:Unit => arAct M.W (polyMat (X:K[X]) n n) x r) =
      ∑ j,polyMat (X:K[X]) n n r j • fun _:Unit => x j:= by
    funext
    simp [arEqSum]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [add216]
  split_ifs with h
  · rw [one_smul,h,add_right_comm]
    exact (iffEquiv _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _
variable {A:AGG} (ℓ:Nat.Primes) {u:ℤ} (hu:u ≠ 0) {e n:ℕ}
/-- 将padicValInt化为积 -/
theorem padicInt2 (u:ℤ) (i:ℕ):(padicValInt ℓ (u^i):ℝ) = i*padicValInt ℓ u:= by
  have:= Fact.mk ℓ.2
  rw [padicValInt,Int.natAbs_pow,Nat.multiplicity_pow,Nat.cast_mul,padicValInt]
include hu
/-- 以乘n的积约束T -/
theorem relBd16 (Γ:A.M.Sub (Fin e)) (hlg:FMS.rank (ratIm (ev u e) Γ) = FMS.rank (ratIm (ev 0 e) Γ)) (n:ℕ) :
    (A.pl ℓ).T.rel (A.realize ℓ (ratIm (ev u e) Γ)) ((A.realize ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.scale (n*padicValInt ℓ u) (A.realize ℓ (ratIm (ev u e) Γ))) ≤ n*A.localReal ℓ (ev 0 e) Γ:= by
  have hΓ:= (A.isPurerank ℓ Γ).1
  refine (relBd18 (A.isPurerank ℓ _).1.1 ((A.pl ℓ).T.map_mem_C _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel28 (A.isPurerank ℓ _).1 (A.isPurerank ℓ (ratIm (ev 0 e) Γ)).1
    (by rw [(A.isPurerank ℓ _).2,(A.isPurerank ℓ _).2,hlg]) (A.map_realize_le ℓ _ Γ) (A.map_realize_le ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicBd (A.sgProd ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicBd (A.sgProd ℓ) hu (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.relBd _ le_sup_left
/-- 用并控制映射 -/
theorem grpBd {Γ:A.M.Sub (Fin e)} {H:A.M.Sub (Fin n)} (hJA:ratIm (trunc ℤ n e) Γ ≤ H) :
    (A.realize ℓ Γ).map (ev u e) ≤ (A.realize ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.scale (n*padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit):= by
  rw [← padicInt2]
  refine (padicBd (A.sgProd ℓ) (pow_ne_zero n hu) (powDvdTrunc u n) (A.isPurerank ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.hIdL]
  exact monoE _ ((A.map_realize_le ℓ _ Γ).trans ((A.realize ℓ).mono hJA))
variable {U:ℕ → A.M.Sub Unit} (mono:Monotone U) (top:U n = ⊤) {𝔫:(A.pl ℓ).T.Sub Unit}
  (hRHId2: ∀ i:ℕ,(A.pl ℓ).T.scale (i*padicValInt ℓ u) (A.realize ℓ (U i)) ≤ 𝔫)
include mono top hRHId2
/-- 用实数嵌入控制和 -/
theorem relLeReal3 {H:A.M.Sub (Fin n)} (hN:ratIm (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.realize ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u*FMS.rank (M:= A.M) (H ⊓ piSp fun j:Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u*FMS.rank H):= by
  set F:ℕ → A.M.Sub (Fin n):= fun i => H ⊓ piSp fun j:Fin n => U (j+i) with hF
  have last:F n = H:= by
    have:(fun j:Fin n => U (j+n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF,this,subEqTop,inf_top_eq]
  have low:(A.pl ℓ).T.scale (padicValInt ℓ (u^n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫:= by
    rw [padicInt2, ← subE2, ← top]
    exact hRHId2 n
  have h:= relLeReal4 (H:= fun i => A.realize ℓ (F i)) (Z:= 𝔫.comap (ev u n)) (q:= padicValInt ℓ u)
    (fun i => (A.isPurerank ℓ _).1)
    (fun i => (A.realize ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.isPurerank ℓ _).2,(A.isPurerank ℓ _).2,last, ← MSys.rel6] at h
  ·
    refine ((A.realize ℓ).mono inf_le_right).trans (comapSmIff.1 ?_)
    rw [grpEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [dep2,A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu),padicInt2]
    exact hRHId2 j
  ·
    have pure:= (A.isPurerank ℓ (F (i+1))).1
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBd21 _ _ _).trans (sup_le_sup ((A.map_realize_le ℓ _ _).trans ((A.realize ℓ).mono ?_)) (comapSmIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shift3]
      exact addBd108 U n i
    · rw [Sub.hIdL]
      refine (padicBd (A.sgProd ℓ) (pow_ne_zero n hu) (powDvdMat u) pure.2.1).trans ?_
      rwa [matEqBot,bot_sup_eq]
/-- 由单调性估计和的上界 -/
theorem relOver7 {Γ:A.M.Sub (Fin e)} (hlg:FMS.rank (ratIm (ev u e) Γ) = FMS.rank (ratIm (ev 0 e) Γ))
    {H:A.M.Sub (Fin n)} (hJA:ratIm (trunc ℤ n e) Γ ≤ H) (hN:ratIm (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.realize ℓ (ratIm (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u*FMS.rank (M:= A.M) (H ⊓ piSp fun j:Fin n => U j)) ≤
      n*A.localReal ℓ (ev 0 e) Γ+ENNReal.ofReal (padicValInt ℓ u*FMS.rank H):= by
  have low:(A.pl ℓ).T.scale (n*padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫:= by
    rw [← subE2, ← top]
    exact hRHId2 n
  have pure:= (A.isPurerank ℓ (ratIm (ev u e) Γ)).1
  have mid:(A.realize ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.scale (n*padicValInt ℓ u) (A.realize ℓ (ratIm (ev u e) Γ)) ≤
      (A.pl ℓ).T.scale (n*padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.realize ℓ H).map (ev u n) :=
    sup_le ((grpBd ℓ hu hJA).trans_eq (sup_comm _ _))
      (((monotoneA _ pure.1 hSSIdMem).2 pure.2.1).trans le_sup_left)
  have h₂:= (A.pl ℓ).T.relBd3 mid 𝔫
  rw [MSys.rel9 _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.relBd2 _ _ 𝔫).trans (add_le_add (relBd16 ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeReal3 ℓ hu mono top hRHId2 hN)
end APF.PadicPure
end
end

/- P.M78307 -/
section
open scoped ENNReal
noncomputable section
namespace APF.AddNeTopLeAdd
open RLat
variable {A:AGG} {ι:Type} [Fintype ι] (ℓ:Nat.Primes) {U U':A.M.Sub ι} {φ:ℝ}
/-- 用实数值定义relOver5 -/
abbrev relOver5 (φ:ℝ) (U U':A.M.Sub ι):ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subA φ (A.realize ℓ U'))).toReal
/-- 核验步长中的IsPure -/
private theorem appE4 (U:A.M.Sub ι):(A.pl ℓ).T.IsPure (A.realize ℓ U):= (A.isPurerank ℓ U).1
/-- 步长中T与∞不等 -/
private theorem relNe24 (hφ:0 ≤ φ) (U U':A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subA φ (A.realize ℓ U')) ≠ ∞ :=
  relNe4 (appE4 ℓ U).2.1 hφ _
/-- 改写证T与∞不等 -/
private theorem relNe26 (d:ArakDeg A) (h:A.StepGen U) (h':A.StepGen U') :
    (A.pl ℓ).T.rel (A.realize ℓ (U ⊔ U')) (A.realize ℓ U ⊔ A.realize ℓ U') ≠ ∞ := by
  classical
  rw [← AGG.matEqRel]
  exact AGG.matNe ℓ (d.summable _ _ (AGG.smsSubmodules h h'))
/-- 化简证函数可求和 -/
theorem summGtLog3 (d:ArakDeg A) (h:A.StepGen U) (h':A.StepGen U') :
    Summable fun ℓ:Nat.Primes => Real.log ℓ*A.locJoinDefect ℓ U U':= by
  classical
  simp only [AGG.mat86]
  exact AGG.summGtLog (d.summable _ _ (AGG.smsSubmodules h h'))
/-- 用φ*rel U U'控制relOver5 -/
theorem relBd20 (hφ:0 ≤ φ) (U U':A.M.Sub ι):relOver5 ℓ φ U U' ≤ φ*rel U U':= by
  have le:= ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FMS.relNe U U'))
    ((A.grpPrimes2 ℓ).relLeReal2 U U' hφ)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hφ,FMS.rel4] at le
/-- 用和控制relOver5 -/
theorem addBd55 (hφ:0 ≤ φ) (U U' hGt_10:A.M.Sub ι) :
    relOver5 ℓ φ U hGt_10 ≤ relOver5 ℓ φ U U'+relOver5 ℓ φ U' hGt_10 :=
  ENNReal.toReal_le_add (relBd47 φ _ _ _) (relNe24 ℓ hφ U U') (relNe24 ℓ hφ U' hGt_10)
/-- 用和控制a.toReal -/
private theorem toRealBd3 {a b c e:ℝ≥0∞} (h:a ≤ b+c+e) (hb:b ≠ ∞) (hc:c ≠ ∞) (he:e ≠ ∞) :
    a.toReal ≤ b.toReal+c.toReal+e.toReal:= by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb,hc⟩) he
/-- 证relOver5对并次可加 -/
theorem addBd76 (d:ArakDeg A) (hφ:0 ≤ φ) (h:A.StepGen U) (h':A.StepGen U') (V:A.M.Sub ι) :
    relOver5 ℓ φ (U ⊔ U') V ≤ relOver5 ℓ φ U V+relOver5 ℓ φ U' V+A.locJoinDefect ℓ U U' :=
  toRealBd3 (relBd23 _ _ _ _) (relNe24 ℓ hφ U V) (relNe24 ℓ hφ U' V) (relNe26 ℓ d h h')
/-- 化简证证relOver5对交次可加 -/
theorem addBd75 (d:ArakDeg A) (hφ:0 ≤ φ) (h:A.StepGen U) (h':A.StepGen U') (V:A.M.Sub ι) :
    relOver5 ℓ φ V (U ⊓ U') ≤ relOver5 ℓ φ V U+relOver5 ℓ φ V U'+A.locJoinDefect ℓ U U':= by
  refine toRealBd3 ?_ (relNe24 ℓ hφ V U) (relNe24 ℓ hφ V U') (relNe26 ℓ d h h')
  rw [AGG.comapMatEq]
  refine relBd36 (appE4 ℓ U) (appE4 ℓ U') (appE4 ℓ _) ?_ hφ _
  simp only [← AGG.comapMatEq,(A.isPurerank ℓ _).2,FMS.rankinf]
/-- 用和控制乘φ的积 -/
theorem relLeAdd (d:ArakDeg A) (hφ:0 ≤ φ) (h:A.StepGen U) (h':A.StepGen U') :
    φ*rel U U' ≤ relOver5 ℓ φ U U'+A.locJoinDefect ℓ U U':= by
  have le:= ENNReal.toReal_le_add (eNNRealLeRel (appE4 ℓ U') (appE4 ℓ (U ⊔ U')) ((A.realize ℓ).mono le_sup_right) hφ _)
    (relNe24 ℓ hφ U U') (relNe26 ℓ d h h')
  rwa [(A.isPurerank ℓ _).2,(A.isPurerank ℓ _).2, ← FMS.subCardEq, ← FMS.subCardEq, ← relEqSub2,
    ENNReal.toReal_ofReal (mul_nonneg hφ (relNonneg U U'))] at le
end APF.AddNeTopLeAdd
end
end

/- P.M92760 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X I J P G:Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
/-- 按定义验证RatTens -/
theorem sumGtGt {W Y M:Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S:(W → Y) → ℚ) (j:(W → Y) → M) (q:W) :
    RatTens S fun z:W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0:= by
  have h:= RatTens.sumGt2 (X:= fun _:W => Y) q (fun _ _ => 1) fun (t:M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl
/-- 化简核对z的等式 -/
theorem univErase11 {W M:Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u:W} (hu:u ≠ p) (z:W → M) :
    eqTens (univ.erase p) z = if ∀ a,a ≠ p → z a = z u then 1 else 0:= by
  have key:(∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p,z a = z b) ↔ ∀ a,a ≠ p → z a = z u:= by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa),fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha),h b (ne_of_mem_erase hb)]
  simp only [eqTens,key]
variable (F:TensVal P) (w:J → G) (T:(V → X) → ℚ) (u:V) (c:X → I) (y:V → P) (q p:P)
/-- 用基数控制F.val -/
theorem polyStar (o:Option (Option V)) {b:P}
    (h:(Set.range fun v:(univ.erase o:Finset _) => elim27 q p y v) = Set.range (elim20 b y)) :
    F.val (labT (tensKron (starE T u c) (eqTens (A:= J) (univ.erase o))) (elim27 q p y)) ≤
      F.val (labT (starE T u c) (elim27 q p y))+F.g (elim20 b y)*Real.log (Fintype.card J):= by
  refine (F.mulLeMax ..).trans (le_of_eq ?_)
  rw [F.logCard2,F.leLogEq h]
/-- 分类时用基数控制F.val -/
theorem polyBd7 :
    F.val (labT (residualPow w T u c) (elim27 q p y)) ≤
      F.val (labT (starE T u c) (elim27 q p y))+F.g (elim20 q y)*Real.log (Fintype.card J):= by
  refine le_trans (F.rkBd ((sumGtGt _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (polyStar F T u c y q p (some none) ?_)
  · refine RatTens.sub' (fun o a => o.elim ((a.1.1.1,(w a.2)⁻¹ • a.1.1.2),a.2) fun _ => a.1) fun z => ?_
    simp only [tensKron,residualPow,starE,univErase11 (u:= some (some u)) (p:= some none) (by simp),Option.elim,
      Option.forall,ne_eq,reduceCtorEq,not_false_eq_true,forall_const,not_true_eq_false,IsEmpty.forall_iff,
      true_and,Option.some.injEq,eq_inv_smul_iff]
    by_cases h:(z (some (some u))).1.2 = (z none).2
    · by_cases hj: ∀ v,(z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h,hj,implies_true,and_self,ite_true,true_and,mul_one]
      · simp [hj]
    · simp [h,Ne.symm h]
  · ext b
    simp [Option.exists]
/-- 分类时用基数控制F.val -/
theorem polyBd19 (hG:MatAlg G T u c) :
    F.val (labT (residualPow w T u c) (elim27 q p y)) ≤
      F.val (labT (starE T u c) (elim27 q p y))+F.g (elim20 p y)*Real.log (Fintype.card J):= by
  choose r hT hc using hG
  refine le_trans (F.rkBd ((sumGtGt _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (polyStar F T u c y q p none ?_)
  · refine RatTens.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1,w a.2 • a.1.1.2),a.2)
      fun v => ((r (w a.1.2) v a.1.1.1,a.1.1.2),a.1.2)) fun z => ?_
    simp only [tensKron,residualPow,starE,univErase11 (u:= some (some u)) (p:= none) (by simp),Option.elim,
      Option.forall,ne_eq,reduceCtorEq,not_false_eq_true,forall_const,not_true_eq_false,IsEmpty.forall_iff,
      true_and,hc]
    by_cases h:(z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj: ∀ v,(z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h,hj,hT,smul_left_cancel_iff,implies_true,and_self,ite_true,true_and,mul_one]
      · simp [hj]
    · simp [h,Ne.symm h]
  · ext b
    simp [Option.exists]
end APF.FlatR.IsPretransitiveSegment
end
end

/- P.M15760 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J:Type} [Fintype J] {π:Equiv.Perm J} {R L:Type} [Fintype R] [Fintype L] {k τ w D i:ℕ} {p:AMAlgD}
  {γ:ℝ} (e₁:Bool × Fin k ↪ Fin τ) (e₂:Fin 3 × Fin k ↪ Fin w) (e₃:Bool ⊕ R ↪ Fin w)
  {A:Bool → (sm75 (Bool ⊕ R) w ⊕ Bool × L → F) → sm3} {c:J → Option (Bool × Fin τ) → F}
/-- 要求SmMask含mask及rowH -/
structure SmMask (D i:ℕ) (p:AMAlgD) (γ:ℝ) (A:Bool → (sm75 (Bool ⊕ R) w ⊕ Bool × L → F) → sm3):Prop where
  mask:Elim5 A
  rowH: ∀ b a θ y,A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hvAux a ≤ 1
  triA: ∀ y:Bool × Bool × L → F,ConstSaturation D i p (∀ b k,y (b,false,k) = y (!b,true,k)) fun t =>
    ∑ a,adjTop (Inl2 a t) * ∑ θ, ∏ b,A b (Sum.elim (Sum.elim a θ) fun q => y (b,q))
  cut: ∀ a,CutWt (fun q:Bool × Bool × L => q.2.1) (2*card L+4*w-wt a*w+2*γ*hvAux a)
    fun y => ∑ θ, ∏ b,A b (Sum.elim (Sum.elim a θ) fun q => y (b,q))
/-- 用基数定义logLeRk -/
def logLeRk {T:Type} (y:(J × sm25 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b:Bool):ℕ :=
  #{p:J × Bool | y ((p.1, .inr (p.2,some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2,some (.inl b))), .inl (.inl false)) = 1}
omit [Val] [Fintype R] in
/-- 选取t使Inl2 a t'↔t'=t -/
lemma exTwoInl {a:Bool ⊕ R → F} (h:hvAux a ≤ 1): ∃ t, ∀ t',Inl2 a t' ↔ t' = t:= by
  have two: ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1):= fun ⟨h0,h1⟩ => by
    have:hvAux a = 2:= by simp [hvAux,wt,card_filter, -sum_boole,h0,h1]
    omega
  rcases aId3 (a (.inl false)) with h0 | h0 <;> rcases aId3 (a (.inl true)) with h1 | h1
  · exact ⟨none,by rintro (_ | _ | _) <;> simp [Inl2,h0,h1]⟩
  · exact ⟨some true,by rintro (_ | _ | _) <;> simp [Inl2,h0,h1]⟩
  · exact ⟨some false,by rintro (_ | _ | _) <;> simp [Inl2,h0,h1]⟩
  · exact absurd ⟨h0,h1⟩ two
omit [Val] in
/-- 由同余性求FilterExp2的值 -/
lemma SmMask.exp (h:SmMask D i p γ A):FilterExp2 D i p 1 0
    (fun y:Bool × Bool × L → F => adjTop (∀ b k,y (b,false,k) = y (!b,true,k)))
    (fun y (μ:sm75 (Bool ⊕ R) w → F) => ∏ b,A b (Sum.elim μ fun q => y (b,q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0:= by
  refine (FilterExp2.ackMem h.triA).congr (fun _ => rfl) fun y n => ?_
  simp only [inlEqSum (U:= Bool ⊕ R),Sum.elim_inl]
  have swap: ∀ (S:(Bool ⊕ R → F) → sm3) (I:amAlg → sm3),
      ∑ t,I t * ∑ a,adjTop (Inl2 a t)*S a = ∑ a,(∑ t,I t*adjTop (Inl2 a t))*S a:= fun S I => by
    simp only [mul_sum,sum_mul,mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (adjTop ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩:= exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t,ht⟩:= exTwoInl (h.rowH _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht,mul_comm _ (adjTop (_ = t)),sum4]
  simp only [(ht t).2 rfl _,pIff]
omit [Val] in
/-- 验证x满足FilterExp2 -/
lemma flatGt {X X' B:Type} [Fintype B] {u m:ℕ} {f:X → sm3} {f':X → B → sm3} {n:X → B → Bool → ℕ}
    (h:FilterExp2 D i p u m f f' n) (r:X' → X) :
    FilterExp2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x):= fun x => h (r x)
omit [Val] in
/-- 由单调性验证FilterExp2 -/
lemma condNeInl (h:SmMask D i p γ A) (C:smMat23 π) (r:J × Bool):FilterExp2 D i p 1 0
    (fun X:J × Bool → Bool × L → F =>
      adjTop (∀ b k,X (cond b (C.fderivInl r) r) (false,k) = X (cond (!b) (C.fderivInl r) r) (true,k)))
    (fun X μ => C.mvPEqEval A X r μ) fun _ μ b => if C.fderivInl r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0:= by
  by_cases n:C.fderivInl r = r
  · refine ((FilterExp2.const (m:= 0) (f:= fun X:J × Bool → Bool × L → F => adjTop (∀ k,X r (false,k) = X r (true,k)))
      (fun _ => (SignExacts.adjTop _).epA) fun _ => oneBd3 _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [smMat23.mvPEqEval,n, ← mul_sum,smEqMul]
  · refine (flatGt h.exp fun X q => X (cond q.1 (C.fderivInl r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [smMat23.mvPEqEval,n,ite_false,Ne,not_false_eq_true,true_and]
omit [Val] [Fintype L] in
/-- 用C.fderivInl刻画量化式 -/
lemma inlCondIff2 (C:smMat23 π) (X:J × Bool → Bool × L → F) :
    (∀ (r:C.InlH) b k,X (cond b (C.fderivInl r) r) (false,k) = X (cond (!b) (C.fderivInl r) r) (true,k)) ↔
      ∀ p k,X p (false,k) = X (C.fderivInl p) (true,k):= by
  refine ⟨fun h p => ?_,fun h r b => ?_⟩
  · rcases C.rep11 p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t,C.pE14] using h (C.rep p) true
  · cases b
    exacts [h r,by simpa [C.pE14] using h (C.fderivInl r)]
omit [Val] [Fintype R] in
/-- 把logLeRk化为基数 -/
lemma idealEqInl (hk:card J ≤ 2^k) (C:smMat23 π) (m:J × Bool → sm75 (Bool ⊕ R) w → F) (b) :
    logLeRk (C.idealA e₁ e₂ e₃ c m) b = #{p:J × Bool | C.toPAct p.2 p.1 ∧ m p (.inl (.inl b)) = 1}:= by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [smMat23.idealA,inrEqElim e₁ e₂ e₃ hk,inr15 e₁ e₂ e₃ hk,pIff,Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.yNe t])
omit [Val] [Fintype R] in
/-- 用外延性验证logLeRk -/
lemma idealEqInlH (hk:card J ≤ 2^k) (C:smMat23 π) (μ:C.InlH → sm75 (Bool ⊕ R) w → F) (b) :
    logLeRk (C.idealA e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r:C.InlH,if C.fderivInl r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0:= by
  rw [idealEqInl e₁ e₂ e₃ hk,card_filter,sum_pair C.conjE]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.rep7,C.repEqR]
  by_cases n:C.fderivInl r = r
  · simp [n,r.2]
  · have:= (C.iffIffYNe (mt (C.iffIffConj _).2 n)).2 r.2
    simp only [n,r.2,Ne]
    simp [smMat23.fderivInl,this]
omit [Val] in
/-- 构造FilterExp2所需见证 -/
theorem inlGtGt (hk:card J ≤ 2^k) (h:SmMask D i p γ A) (hc:NameKind c π) :
    FilterExp2 D i p (2*card J) (card J*card L)
      (fun x:J × Bool × L → F => adjTop (∀ y i,x (y,false,i) = x (π y,true,i)))
      (fun x y => inlGt e₁ e₂ e₃ A c x y*PrA y) fun _ y => logLeRk y:= by
  obtain ⟨C⟩:= smMat67 π
  refine (((FilterExp2.inlMemInr fun r:C.InlH => condNeInl h C r).comapMap (m':= card J*card L) (fun _ _ => 1) mat73
    (fun _ _ => SignExacts.ackMem.epA) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul,prodId,inlCondIff2,smEqMat4 C]
  · simp only [idealGtRep e₁ e₂ e₃ hk h.mask hc C,Fintype.sum_prod_type,one_mul,funext (idealEqInlH e₁ e₂ e₃ hk C _)]
omit [Val] in
/-- 分类时用2*logLeRk y b控制权重 -/
theorem inrLeMul3 (hk:card J ≤ 2^k) (h:Elim5 A) (hc:NameKind c π) {x y}
    (n:inlGt e₁ e₂ e₃ A c x y*PrA y ≠ 0) (b) :
    wt (fun r:J × Bool => y ((r.1, .inr (r.2,some (.inl b))), .inl (.inl true))) ≤ 2*logLeRk y b:= by
  obtain ⟨C⟩:= smMat67 π
  obtain ⟨m,hm,rfl⟩:= ideal22 e₁ e₂ e₃ hk h hc C n
  rw [idealEqInl e₁ e₂ e₃ hk,two_mul]
  refine (card_le_card (t:= _ ∪ image C.fderivInl _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter,mem_univ,true_and,smMat23.idealA,inrEqElim e₁ e₂ e₃ hk,Option.elim] at hr
  have ne:C.σ r.2 r.1 ≠ r.1:= prodIndep (left_ne_zero_of_mul_eq_one hr)
  rw [one2 ne,one_mul] at hr
  simp only [mem_union,mem_image,mem_filter,mem_univ,true_and]
  by_cases t:C.toPAct r.2 r.1
  · exact .inl ⟨t,hr⟩
  · exact .inr ⟨C.fderivInl r,⟨(C.iffIffYNe ne).2 t,by rw [← hm]; exact hr⟩,C.pE14 r⟩
omit [Val] in
/-- 选取ρ满足非等条件 -/
theorem inr11 (hk:card J ≤ 2^k) (h:Elim5 A) (hc:NameKind c π): ∃ ρ:J → Bool → F, ∀ x y,
    inlGt e₁ e₂ e₃ A c x y*PrA y ≠ 0 → ∀ j s o,y ((j, .inr (s,o)), .inl (.inl false)) = ρ j s:= by
  obtain ⟨C⟩:= smMat67 π
  refine ⟨fun j s => adjTop (C.toPAct s j),fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩:= ideal22 e₁ e₂ e₃ hk h hc C n
  exact inr15 e₁ e₂ e₃ hk C ..
end
end APF.DCB.HtTransferA
end

/- P.M61698 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J:Type} [Fintype J] {π:Equiv.Perm J} {R L:Type} [Fintype R] [Fintype L] {k τ w D i:ℕ} {p:AMAlgD}
  {γ:ℝ} (e₁:Bool × Fin k ↪ Fin τ) (e₂:Fin 3 × Fin k ↪ Fin w) (e₃:Bool ⊕ R ↪ Fin w)
  {A:Bool → (sm75 (Bool ⊕ R) w ⊕ Bool × L → F) → sm3} {c:J → Option (Bool × Fin τ) → F}
/-- 将积写作α值 -/
def smMat23.mat19 (C:smMat23 π) (α:J × sm25 (Bool ⊕ R) → F) (r:J × Bool) (μ:sm75 (Bool ⊕ R) w → F):Prop :=
  ∀ o:Option (Bool ⊕ R),adjTop (C.σ r.2 r.1 ≠ r.1)*o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2,o))
/-- 用求和定义sm367 -/
def smMat23.sm367 (C:smMat23 π) (A:Bool → (sm75 (Bool ⊕ R) w ⊕ Bool × L → F) → sm3) (α:J × sm25 (Bool ⊕ R) → F)
    (X:J × Bool → Bool × L → F) (r:J × Bool):sm3 :=
  ∑ μ,(adjTop (C.mat19 α r μ)*if C.fderivInl r = r then 1 else adjTop (C.mat19 α (C.fderivInl r) μ))*C.mvPEqEval A X r μ
/-- 用和定义dimA -/
def dimA (c:J → Option (Bool × Fin τ) → F) (l w:ℕ) (γ:ℝ) (α:J × sm25 (Bool ⊕ R) → F) (r:J × Bool):ℝ :=
  (if c r.1 none = 1 then 1 else 0:ℝ)*(l+5/2*w)-wt (fun o => α (r.1, .inr (r.2,o)))*w/2 +
    γ*wt fun b => α (r.1, .inr (r.2,some (.inl b)))
omit [Val] in
/-- 用外延性，把求和化为积 -/
lemma inlE59 (hk:card J ≤ 2^k) (h2:Elim5 A) (h:NameKind c π) (C:smMat23 π) (α:J × sm25 (Bool ⊕ R) → F) (x) :
    ∑ y,adjTop (∀ j,y (j, .inl (.inl true)) = α j)*(inlGt e₁ e₂ e₃ A c x y*PrA y) =
      adjTop (∀ j b,c j none = α (j, .inl b)) * ∑ v, ∏ r:C.InlH,C.sm367 A α (mat73 x v) r:= by
  rw [idealGtRep e₁ e₂ e₃ hk h2 h C,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [smMat23.sm367, ← sum8,mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split:(∀ j,C.idealA e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b,c j none = α (j, .inl b)) ∧ ∀ p,C.mat19 α p (μ (C.rep p)):= by
    simp only [Prod.forall,Sum.forall,forall_and,smMat23.idealA,inrEqElim e₁ e₂ e₃ hk,smMat23.mat19]
    rfl
  rw [propextExactsEq split,smEqMul, ← prodId fun p => C.mat19 α p (μ (C.rep p)),prod_pair C.conjE]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep7,C.repEqR]; congr)
omit [Val] in
/-- 反证证c为一 -/
lemma condEqOne (h:NameKind c π) (C:smMat23 π) {r:J × Bool} (n:C.fderivInl r ≠ r) (b:Bool) :
    c (cond b (C.fderivInl r) r).1 none = 1:= by
  refine by_contra fun t => n ((C.iffIffConj r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t),(C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]
section
variable {Λ:Type} {sd:Λ → Bool} {vr:J × Bool → Bool × L → Λ} {α:J × sm25 (Bool ⊕ R) → F} {r:J × Bool}
omit [Val] [Fintype L] in
/-- 化简验证CutWt -/
lemma cutGtSm2 (C:smMat23 π) {t:Bool} (h0: ∀ q,sd (vr r q) = t) (h1: ∀ q,sd (vr (C.fderivInl r) q) = t) :
    CutWt sd 0 fun z => C.sm367 A α (fun p q => z (vr p q)) r:= by
  refine .detLog t fun z z' e => ?_
  have: ∀ b q,z (vr (cond b (C.fderivInl r) r) q) = z' (vr (cond b (C.fderivInl r) r) q):= by
    rintro (_ | _) q; exacts [e _ (h0 q),e _ (h1 q)]
  simp only [smMat23.sm367,smMat23.mvPEqEval,this,fun q => e _ (h0 q)]
omit [Val] in
/-- 用congr推出CutWt -/
lemma cutGtSm6 (_hValuePos_30:0 ≤ γ) (C:smMat23 π) (n:C.fderivInl r = r)
    (h0: ∀ q,sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutWt sd (dimA c (card L) w γ α r) fun z => C.sm367 A α (fun p q => z (vr p q)) r:= by
  have n':= (C.iffIffConj r).1 n
  by_cases t: ∀ o,0 = α (r.1, .inr (r.2,o))
  swap
  · exact CutWt.aevalIff.congr fun z => by simp [smMat23.sm367,smMat23.mat19,n',t]
  refine ((CutWt.inlMemInr fun i => CutWt.cutWtGt (vr r (false,i)) (vr r (true,i))).mono ?_).congr fun z => ?_
  · by_cases u:c r.1 none = 1 <;> simp [dimA,h0, ← t,wt,u]
  · simp [smMat23.sm367,smMat23.mat19,smMat23.mvPEqEval,n,n', ← t,smEqMul,prodId]
omit [Val] in
/-- 构造CutWt所需见证 -/
lemma cutGtSm3 (h:SmMask D i p γ A) (hc:NameKind c π) (C:smMat23 π) (n:C.fderivInl r ≠ r)
    (h0: ∀ b q,sd (vr (cond b (C.fderivInl r) r) q) = q.1) :
    CutWt sd (dimA c (card L) w γ α r+dimA c (card L) w γ α (C.fderivInl r))
      fun z => C.sm367 A α (fun p q => z (vr p q)) r:= by
  have n0:C.σ r.2 r.1 ≠ r.1:= mt (C.iffIffConj r).2 n
  have n1:C.σ (C.fderivInl r).2 (C.fderivInl r).1 ≠ (C.fderivInl r).1:= mt (C.iffIffConj _).2 (by rw [C.pE14]; exact n.symm)
  let a:Bool ⊕ R → F:= fun j => α (r.1, .inr (r.2,some j))
  by_cases t:(∀ o:Option _,α (r.1, .inr (r.2,o)) = o.elim 1 a) ∧
    ∀ o:Option _,α ((C.fderivInl r).1, .inr ((C.fderivInl r).2,o)) = o.elim 1 a
  swap
  · refine CutWt.aevalIff.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [ite_eq_right n,mul11] at e
    obtain ⟨a0,a1⟩:= prodIndep e
    simp only [smMat23.mat19,one2 n0,one2 n1,one_mul] at a0 a1
    simp only [a, ← a0, ← a1,Option.elim_some,implies_true,and_self]
  have am: ∀ μ:sm75 (Bool ⊕ R) w → F,C.mat19 α r μ ∧ C.mat19 α (C.fderivInl r) μ ↔ (fun j => μ (.inl j)) = a:= fun μ => by
    simp only [smMat23.mat19,one2 n0,one2 n1,one_mul,t.1,t.2,and_self,Option.forall,Option.elim,true_and,
      funext_iff]
  refine (((h.cut a).suppAlg (fun q => vr (cond q.1 (C.fderivInl r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0:= condEqOne hc C n false
    have u1:= condEqOne hc C n true
    have wo:wt (fun o:Option _ => o.elim 1 a) = 1+wt a:= by
      rw [wt,wt,card_filter,card_filter,Fintype.sum_option]; rfl
    simp only [Bool.cond_true,Bool.cond_false] at u0 u1
    simp only [dimA,u0,u1,t.1,t.2,wo,ite_true,Option.elim_some,hvAux]
    push_cast; ring
  · simp only [smMat23.sm367,smMat23.mvPEqEval,ite_eq_right n,mul11,am,inlEqSum (U:= Bool ⊕ R),Sum.elim_inl, ← mul_sum,sum4]
end
omit [Val] in
/-- 用cutGtSm6推出CutWt -/
lemma cutGtInl (_hk:card J ≤ 2^k) (hValuePos_30:0 ≤ γ) (h:SmMask D i p γ A) (hc:NameKind c π) (C:smMat23 π)
    (α:J × sm25 (Bool ⊕ R) → F) (s:Bool) :
    CutWt (fun q:J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j,dimA c (card L) w γ α (j,s))
      fun x => ∑ v, ∏ r:C.InlH,C.sm367 A α (mat73 x v) r:= by
  let sd:= Sum.elim (fun q:J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q:J × L => decide (c q.1 none = 1) && !s
  let vr:= fun (p:J × Bool) (q:Bool × L) =>
    (if q.1 = p.2 then .inl (p.1,q) else .inr (p.1,q.2):J × Bool × L ⊕ J × L)
  let cs:= fun p:J × Bool => if p.2 = s then dimA c (card L) w γ α p else 0
  have side: ∀ p q,sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2):= by
    rintro ⟨j,_ | _⟩ ⟨_ | _,i⟩ <;> cases s <;> simp [sd,vr]
  have powNeZero: ∀ r:C.InlH,CutWt sd (cs r+if C.fderivInl r = r then 0 else cs (C.fderivInl r))
      fun z => C.sm367 A α (fun p q => z (vr p q)) r:= fun ⟨r,_⟩ => by
    have prodEqMul:(C.fderivInl r).2 = r.2:= rfl
    by_cases e:r.2 = s <;> by_cases n:C.fderivInl r = r <;> simp only [cs,prodEqMul,e,n,ite_true,ite_false,add_zero]
    · exact cutGtSm6 hValuePos_30 C n fun q => by simp [side,e]
    · refine cutGtSm3 h hc C n fun b q => ?_
      rw [side,condEqOne hc C n b]; cases b <;> simp [prodEqMul,e]
    · exact cutGtSm2 C (t:= decide (c r.1 none = 1) && r.2) (fun q => by simp [side,e]) fun q => by simp [side,e,n]
    · have u0:= condEqOne hc C n false
      have u1:= condEqOne hc C n true
      simp only [Bool.cond_true,Bool.cond_false] at u0 u1
      exact cutGtSm2 C (t:= r.2) (fun q => by simp [side,e,u0]) fun q => by simp [side,e,u1,prodEqMul]
  refine ((CutWt.mprA _ (CutWt.inlMemInr powNeZero)).mono (le_of_eq ?_)).congr fun x => ?_
  · have: ∑ p,cs p = ∑ j,dimA c (card L) w γ α (j,s):= by simp [cs,Fintype.sum_prod_type]
    rw [← this,sum_pair C.conjE cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr,apply_ite (Sum.elim x _),Sum.elim_inl,Sum.elim_inr]
    rfl
omit [Val] in
/-- 验证积满足CutWt -/
theorem cutOutGtInl (hk:card J ≤ 2^k) (hValuePos_30:0 ≤ γ) (h:SmMask D i p γ A) (hc:NameKind c π)
    (α:J × sm25 (Bool ⊕ R) → F) :
    CutWt (fun q:J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none)*(card L+3*w)-wt α*w/4 +
        γ*wt fun r:J × Bool × Bool => α (r.1, .inr (r.2.1,some (.inl r.2.2))))
      fun x => ∑ y,adjTop (∀ j,y (j, .inl (.inl true)) = α j)*(inlGt e₁ e₂ e₃ A c x y*PrA y):= by
  obtain ⟨C⟩:= smMat67 π
  by_cases q: ∀ j b,c j none = α (j, .inl b)
  swap
  · exact CutWt.aevalIff.congr fun x => by rw [inlE59 e₁ e₂ e₃ hk h.mask hc C,valEqZero9 q,zero_mul]
  have total: ∑ j,dimA c (card L) w γ α (j,false) + ∑ j,dimA c (card L) w γ α (j,true) =
      2*(wt (c · none)*(card L+3*w)-wt α*w/4) +
        γ*wt fun r:J × Bool × Bool => α (r.1, .inr (r.2.1,some (.inl r.2.2))):= by
    simp only [dimA,wt,card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type, ← q,Nat.cast_sum,
      Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fintype.sum_bool,sum_add_distrib,sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos:0 ≤ γ*wt fun r:J × Bool × Bool => α (r.1, .inr (r.2.1,some (.inl r.2.2))):= by positivity
  obtain ⟨s,hs⟩: ∃ s, ∑ j,dimA c (card L) w γ α (j,s) ≤ wt (c · none)*(card L+3*w)-wt α*w/4 +
      γ*wt fun r:J × Bool × Bool => α (r.1, .inr (r.2.1,some (.inl r.2.2))):= by
    by_contra! H
    linarith [H false,H true]
  exact ((cutGtInl hk hValuePos_30 h hc C α s).mono hs).congr fun x => by
    rw [inlE59 e₁ e₂ e₃ hk h.mask hc C,one2 q,one_mul]
end
end APF.DCB.HtTransferA
end

/- P.M48296 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J smEnd L:Type} [Fintype J] [Fintype smEnd] [Fintype L] {t n:ℕ} (g:ℕ → Equiv.Perm J) (D:ℕ)
  (e₄:smEnd ↪ Fin t) (e₅:Fin n ↪ Fin t)
/-- 用和定义htTransfer -/
def htTransfer (D:ℕ):ℕ:= (D+1)*(2*6^D+2*6^D)+(D+1)+5
/-- 定义htTransfer7 -/
abbrev htTransfer7 (D:ℕ):= ((Fin (D+1) → Prop) × (Fin (D+1) → F)) × (Bool → Prop) × F × F
omit [Fintype J] [Fintype smEnd] in
/-- 用smSmCard2推出sm14 -/
lemma smGtSpan {κ:Type} (ρ:J × (Bool ⊕ smEnd) → κ) (o:κ) (y:J) {v:(κ → F) → J → F} {u:(κ → F) → F}
    (hvAux: ∀ j,CompH (v · j)) (hu:CompH u) (ψ:htTransfer7 D → F):sm14 (8*2^htTransfer D) fun z => adjTop (z o =
      ψ ((Rk2 g (idealSpan4 fun p => z (ρ p)) D y,fun s => v z ((valStrictBd g D s)⁻¹ y)),idealSpan4 (fun p => z (ρ p)) y,v z y,u z)):= by
  have l: ∀ {f:(κ → F) → F},CompH f → MvPInlCarrier 1 f:= fun ⟨i,φ,h⟩ => funext h ▸ MvPInlCarrier.ackMem i φ
  have t: ∀ j,MvPInlCarrier 2 fun z:κ → F => idealSpan4 (fun p => z (ρ p)) j:= fun j => (MvPInlCarrier.exHt _).starE (.exHt _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f:= fun (s:Fin (D+1)) j => (powGtRk g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have elimPos:= cardGt11 fun s => (f s ((valStrictBd g D s)⁻¹ y)).starE (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view:= (elimPos.starE (cardGt11 fun s => l (hvAux ((valStrictBd g D s)⁻¹ y))) Prod.mk).starE
    ((t y).starE ((l (hvAux y)).starE (l hu) Prod.mk) Prod.mk) fun a b => ψ (a,b)
  exact smSmCard2 (((MvPInlCarrier.exHt o).starE view fun a b => adjTop (a = b)).mono (by simp [htTransfer]; omega))
/-- 验证匹配的cond -/
def htTransfer7.finAdj {D:ℕ} (b:Bool) (p:htTransfer7 D):Prop:= cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s,p.1.1 s)
/-- 由cond构造valLtOne5 -/
def htTransfer7.valLtOne5 {D:ℕ} (b:Bool) (p:htTransfer7 D):F:= cond b (adjTop (p.2.1 true)*p.2.2.1) (selA p.1.1 p.1.2)
variable {ι:Type} [Nonempty ι] (ρ:J × (Bool ⊕ smEnd) → ι) (ρ':J × L → ι)
omit [Val] in
omit [Fintype smEnd] in
/-- 用sm40推出sm4 -/
lemma smCard14:sm4 (card (Bool × J)*(8*2^htTransfer D))
    fun (z:ι → F) (p:Bool × J) => adjTop (finAdj g D (fun p => z (ρ p)) p.1 p.2):= by
  let _:= Val.aevalEqZero_2
  exact sm40 (smGt fun p:Bool × J => smGtSpan g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => adjTop (u.finAdj p.1)) fun z => propextExactsEq funext_iff
omit [Val] in
/-- 构造sm4所需见证 -/
lemma cardGtBd (hk:card J < 2^n) (r:Bool × J → ι):sm4 (card Bool*((card J+1)*(6*n+1)))
    fun (z:ι → F) (p:Bool × Fin (card J+1) × Fin n) => valLeOne n (addBd2 (fun j => z (r (p.1,j)) = 1) p.2.1) p.2.2:= by
  let _:= Val.aevalEqZero_2
  refine sm40 (smGt fun b => smGtBd (act:= fun z j => z (.inl (r (b,j))))
    (r:= fun z t i => z (.inr (b,t,i))) (fun _ => .exHt _) fun _ _ => .exHt _) fun z => propextExactsEq ?_
  simp only [funext_iff,Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact kId ((card_le_univ _).trans_lt hk),
    fun h => congrFun (aId2 h)⟩
/-- 按左右分支定义setoidMem -/
def setoidMem (c:J × (Bool ⊕ smEnd) → F) (ν:Bool → J → Fin n → F) (z:J × L → F) (j:J):sm23 (t+1) L → F :=
  Sum.elim (comapE g D e₄ e₅ c ν j) fun p => valLtOne5 g D c (fun y => z (y,p.2)) p.1 j
omit [Val] in
omit [Fintype smEnd] in
/-- 用smGtSpan推出sm4 -/
lemma smGtSetoidMem (r:Bool → J → Fin n → ι):sm4 (card (J × sm23 (t+1) L)*(8*2^htTransfer D))
    fun (z:ι → F) (p:J × sm23 (t+1) L) =>
      setoidMem g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2:= by
  let _:= Val.aevalEqZero_2
  let κ:= ι ⊕ J × sm23 (t+1) L
  refine sm40 (smGt ?_) fun z => propextExactsEq funext_iff
  rintro ⟨y,(_ | ⟨b,i⟩) | i⟩
  · exact smGtSpan g D (κ:= κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjTop (u.2.1 true ∨ u.finAdj true)
  · refine i.cases (smGtSpan g D (κ:= κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjTop (u.finAdj b)) fun j => ?_
    exact smGtSpan g D (κ:= κ) (fun p => .inl (ρ p)) _ y
      (fun y => extendGt e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (extendGt e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.finAdj b then u.2.2.2 else u.valLtOne5 b
  · exact smGtSpan g D (κ:= κ) (fun p => .inl (ρ p)) _ y (fun y => .exHt (.inl (ρ' (y,i.2)))) (.const 0)
      (htTransfer7.valLtOne5 i.1)
omit [Fintype smEnd] in
/-- 用外延性传递sm14条件 -/
lemma elimGt8 [Nonempty J] (hk:card J < 2^n) {s:ℕ} {Φ:(ι ⊕ J × sm23 (t+1) L → F) → sm3} (h:sm14 s Φ) :
    sm14 (card J*(50*2^htTransfer D*(n+card (sm23 (t+1) L)+1))+s) fun z:ι → F => Φ (Sum.elim z fun p =>
      setoidMem g D e₄ e₅ (fun p => z (ρ p)) (rkId2 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2):= by
  have f:= (smCard14 g D ρ).use ((cardGtBd hk Sum.inr).use
    ((smGtSetoidMem g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b,(Fintype.equivFin J y).castSucc,i)).use
      (smGt5 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine sm27 (sm40 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr,id,Sum.elim_inl,Sum.elim_inr,pIff]; congr!
  · have n0:1 ≤ card J:= Fintype.card_pos
    have l2A:1 ≤ 2^htTransfer D:= Nat.one_le_two_pow
    simp only [Fintype.card_prod J,Fintype.card_prod Bool,Fintype.card_prod (Fin _),Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N,2^htTransfer D = a,card (sm23 (t+1) L) = l at *
    obtain ⟨N,rfl⟩:= Nat.exists_eq_add_of_le n0
    obtain ⟨a,rfl⟩:= Nat.exists_eq_add_of_le l2A
    ring_nf
    omega
end
end APF.DCB.HtTransferA
end

/- P.M92246 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
section
variable {I I' T T' U:Type} (equivRefl:I ≃ I') (eT:T ↪ T')
/-- 通过prodMap构造equivEmb -/
def equivEmb:I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  equivRefl.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
/-- 通过extend构造extendRefl -/
def extendRefl (y:I × ((Bool ⊕ T) ⊕ U) → F):I' × ((Bool ⊕ T') ⊕ U) → F:= Function.extend (equivEmb equivRefl eT) y 0
omit [Val] in
/-- 将extendRefl值化为y p -/
lemma equivRefl8 (y:I × ((Bool ⊕ T) ⊕ U) → F) (p):extendRefl equivRefl eT y (equivEmb equivRefl eT p) = y p :=
  (equivEmb equivRefl eT).injective.extend_apply ..
omit [Val] in
/-- 核对extendRefl与y相等 -/
lemma equivEqInl (y:I × ((Bool ⊕ T) ⊕ U) → F) (i b):extendRefl equivRefl eT y (equivRefl i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  equivRefl8 equivRefl eT y (i, .inl (.inl b))
omit [Val] in
/-- 核对extendRefl与y相等 -/
lemma equivEqInr2 (y:I × ((Bool ⊕ T) ⊕ U) → F) (i u):extendRefl equivRefl eT y (equivRefl i, .inr u) = y (i, .inr u) :=
  equivRefl8 equivRefl eT y (i, .inr u)
omit [Val] in
/-- 按定义求extendRefl的值 -/
lemma equivEqExtend (y:I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extendRefl equivRefl eT y (equivRefl i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t:= by
  by_cases q: ∃ s,eT s = t
  · obtain ⟨s,rfl⟩:= q
    exact (equivRefl8 equivRefl eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q,extendRefl,Function.extend_apply']; · rfl
    rintro ⟨⟨_,(_ | s) | _⟩,h⟩ <;> simp [equivEmb] at h
    exact q ⟨s,h.2⟩
omit [Val] in
/-- 核对extendRefl对PrA的影响 -/
lemma mapInlInrEq (y:I × ((Bool ⊕ T) ⊕ U) → F):PrA (extendRefl equivRefl eT y) = PrA y:= by
  rw [inl3,inl3]
  simp only [InlInl,equivRefl.surjective.forall,equivRefl.surjective.exists,equivEqInl,equivEqInr2,equivEqExtend,funext_iff,extendIff,
    equivRefl.injective.eq_iff]
omit [Val] in
/-- 逐点，把y化为extendRefl -/
lemma yEqRefl2 {y:I' × ((Bool ⊕ T') ⊕ U) → F} (h: ∀ p,(¬ ∃ a,equivEmb equivRefl eT a = p) → y p = 0) :
    y = extendRefl equivRefl eT fun p => y (equivEmb equivRefl eT p):= funext fun p => by
  by_cases q: ∃ a,equivEmb equivRefl eT a = p
  · obtain ⟨a,rfl⟩:= q; rw [equivRefl8]
  · rw [h p q,extendRefl,Function.extend_apply' _ _ _ q]; rfl
end
variable {J smEnd R L S T:Type} [Fintype J] [Fintype smEnd] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i:ℕ} {p:AMAlgD} {γ:ℝ}
/-- MatSrc含e₁及e₂ -/
structure MatSrc (smEnd R S T:Type) (k t n w:ℕ) where
  e₁:Bool × Fin k ↪ Fin (t+1)
  e₂:Fin 3 × Fin k ↪ Fin w
  e₃:Bool ⊕ R ↪ Fin w
  e₄:smEnd ↪ Fin t
  e₅:Fin n ↪ Fin t
  e₆:sm25 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇:sm49 (Bool ⊕ R) (t+1) ↪ T
  flag: ∀ s b,e₆ (.inr (s,some (.inl b))) = .inl (s,b)
variable (E:MatSrc smEnd R S T k t n w) (g:ℕ → Equiv.Perm J) (M:ℕ)
  (A:Bool → (sm75 (Bool ⊕ R) w ⊕ Bool × L → F) → sm3)
/-- 用prodCongr定义equivRefl -/
def MatSrc.equivRefl (J:Type):J × sm25 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S):= (Equiv.refl J).prodCongr E.e₆
/-- 由inlGt构造sEval -/
def MatSrc.sEval (c:J × (Bool ⊕ smEnd) → F) (z:J × L → F) (y:(J × sm25 (Bool ⊕ R)) × BtA (Bool ⊕ R) (t+1) w → F):sm3 :=
  inlGt E.e₁ E.e₂ E.e₃ A (comapE g M E.e₄ E.e₅ c (rkId2 g M c n)) (fun p => valLtOne5 g M c (fun y => z (y,p.2.2)) p.2.1 p.1) y
/-- 取匹配中的积 -/
def MatSrc.IsOpenIsConnected (z:(J × (Bool ⊕ smEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F):sm3 :=
  adjTop (∀ p,(¬ ∃ a,equivEmb (E.equivRefl J) E.e₇ a = p) → z (.inr p) = 0) *
    E.sEval g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (equivEmb (E.equivRefl J) E.e₇ p))
variable {A}
omit [Fintype smEnd] in
/-- 用sm40推出sm14 -/
lemma smCard11 (hA: ∀ b,sm14 s (A b)) (hk:card J ≤ 2^k) (hn:card J < 2^n) :
    sm14 (card J*(card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w))+50*2^htTransfer M*(n+card (sm23 (t+1) L)+1) +
      1000*(s+card (sm25 (Bool ⊕ R) × BtA (Bool ⊕ R) (t+1) w)+card (sm66 (Bool ⊕ R) k w L)+1)))
      (E.IsOpenIsConnected g M A):= by
  rcases isEmpty_or_nonempty J with hJA | hJA
  · exact sm40 oneGt fun z => by simp [MatSrc.IsOpenIsConnected,MatSrc.sEval,inlGt]
  let ι:= (J × (Bool ⊕ smEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes:= smGtProd fun j:J => smGt5 (κ:= ι ⊕ J × sm23 (t+1) L)
    (smCard5 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j,i)) fun p => .inl (.inr (equivEmb (E.equivRefl J) E.e₇ ((j,p.1),p.2))))
  have valBd20:= elimGt8 g M E.e₄ E.e₅ (ι:= ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero:= smGt fun p => smGt2 (ι:= ι) (.exHt (.inr p)) (.exHt (.inr p)) (.exHt (.inr p)) fun a _ _ =>
    (¬ ∃ a,equivEmb (E.equivRefl J) E.e₇ a = p) → a = 0
  refine sm27 (sm40 (zero.mul valBd20) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J,Fintype.card_prod (J × _),Fintype.card_prod (_ ⊕ S)]; ring
omit [Val] [Fintype smEnd] [Fintype S] [Fintype T] in
/-- CoeffSupp对幂的封闭性 -/
lemma addLeCard8 (hA: ∀ b y,CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) (z) :
    CoeffSupp i (i+1) (E.IsOpenIsConnected g M A z) ∧ idealEqLog D (E.IsOpenIsConnected g M A z) ≤ 2^(card J*(card (sm66 (Bool ⊕ R) k w L)+4*s)) :=
  ⟨(SignExacts.adjTop _).epA.mul (.inlMemInr fun _ _ => (addLeCard5 _ _ _ A hA ..).1),
    mulBd38.trans (prodLeCard2 fun _ => (addLeCard5 _ _ _ A hA ..).2)⟩
omit [Fintype smEnd] in
omit [Val] in
/-- 由sum_congr推得elimEqRefl -/
lemma elimEqRefl (c z) (G:((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → sm3) :
    ∑ y,G y*(E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y) =
      ∑ y,G (extendRefl (E.equivRefl J) E.e₇ y)*(E.sEval g M A c z y*PrA y):= by
  simp only [MatSrc.IsOpenIsConnected,Sum.elim_inl,Sum.elim_inr,mul_assoc,mul_left_comm (G _) (adjTop _),extendIdL]
  exact sum_congr rfl fun y _ => by
    change G (extendRefl _ _ y)*(E.sEval g M A c z (fun p => extendRefl _ _ y _)*PrA (extendRefl _ _ y)) = _
    simp only [equivRefl8,mapInlInrEq]
omit [Fintype smEnd] [Fintype S] [Fintype T] in
omit [Val] in
/-- 改写证使y与extendRefl相等 -/
lemma yEqRefl {c z y} (h:E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0) :
    ∃ y₀,y = extendRefl (E.equivRefl J) E.e₇ y₀ ∧ E.sEval g M A c z y₀*PrA y₀ ≠ 0:= by
  rw [MatSrc.IsOpenIsConnected,mul_assoc] at h
  have e:= yEqRefl2 (y:= y) _ _ (prodIndep (left_ne_zero_of_mul h))
  refine ⟨_,e, ?_⟩
  rw [← mapInlInrEq (E.equivRefl J) E.e₇, ← e]
  exact right_ne_zero_of_mul h
omit [Fintype J] [Fintype smEnd] [Fintype R] [Fintype S] [Fintype T] in
omit [Val] in
/-- 改写求extendRefl的值 -/
lemma equivEqInr (y:(J × sm25 (Bool ⊕ R)) × BtA (Bool ⊕ R) (t+1) w → F) (j s b r) :
    extendRefl (E.equivRefl J) E.e₇ y ((j, .inl (s,b)), .inl (.inl r)) = y ((j, .inr (s,some (.inl b))), .inl (.inl r)):= by
  rw [← E.flag]; exact equivEqInl (E.equivRefl J) E.e₇ y (j,_) r
/-- 用基数定义encardBd2 -/
def encardBd2 (y:(J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b:Bool):ℕ :=
  #{p:J × Bool | y ((p.1, .inl (p.2,b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2,b)), .inl (.inl false)) = 1}
omit [Fintype smEnd] [Fintype R] [Fintype S] [Fintype T] in
omit [Val] in
/-- 将encardBd2值化为logLeRk y -/
lemma encardBdE (y:(J × sm25 (Bool ⊕ R)) × BtA (Bool ⊕ R) (t+1) w → F):encardBd2 (extendRefl (E.equivRefl J) E.e₇ y) = logLeRk y:= by
  funext b; simp only [encardBd2,logLeRk,equivEqInr]
variable (hk:card J ≤ 2^k) (hn:card J < 2^n) (h:SmMask D i p γ A) {c:J × (Bool ⊕ smEnd) → F} {μ:J → J}
  (hμ:InlGrind c μ)
include hk hn h hμ
omit [Fintype smEnd] in
omit [Val] in
/-- 构造FilterExp2所需见证 -/
theorem elim34:FilterExp2 D i p (2*card J) (card J*card L)
    (fun z:J × L → F => adjTop (∀ a b,InlInrH (fun j k => c (j,k)) a b → ∀ k,z (a,k) = z (b,k)))
    (fun z y => E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y) fun _ y => encardBd2 y:= by
  obtain ⟨π,h1,h2⟩:= hμ.cardLeFac (g:= g) (D:= M) E.e₄ E.e₅ hn
  refine (flatGt (inlGtGt E.e₁ E.e₂ E.e₃ hk h h1) fun (z:J × L → F) p =>
    valLtOne5 g M c (fun y => z (y,p.2.2)) p.2.1 p.1).congr (fun z => propextExactsEq ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y,k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y,k)).2 (fun y => H y k) a b m⟩
  · simp only [elimEqRefl,encardBdE,MatSrc.sEval]
omit [Fintype smEnd] [Fintype S] [Fintype T] in
omit [Val] in
/-- 以乘2的积约束权重 -/
theorem inlLeBd (z y) (H:E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0) (b) :
    wt (fun r:J × Bool => y ((r.1, .inl (r.2,b)), .inl (.inl true))) ≤ 2*encardBd2 y b:= by
  obtain ⟨π,h1, -⟩:= hμ.cardLeFac (g:= g) (D:= M) E.e₄ E.e₅ hn
  obtain ⟨y,rfl,H'⟩:= yEqRefl E g M H
  simp only [encardBdE,equivEqInr]
  exact inrLeMul3 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b
omit [Fintype smEnd] [Fintype S] [Fintype T] in
omit [Val] in
/-- 选取ρ满足非等条件 -/
theorem elimNeInl: ∃ ρ:J × Bool × Bool → F, ∀ z y,E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0 →
    ∀ r:J × Bool × Bool,y ((r.1, .inl r.2), .inl (.inl false)) = ρ r:= by
  obtain ⟨π,h1, -⟩:= hμ.cardLeFac (g:= g) (D:= M) E.e₄ E.e₅ hn
  obtain ⟨ρ,hρ⟩:= inr11 E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1,fun z y H r => ?_⟩
  obtain ⟨y,rfl,H'⟩:= yEqRefl E g M H
  exact (equivEqInr E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)
omit [Fintype smEnd] in
omit [Val] in
/-- 验证积满足CutWt -/
theorem cutGtInl2 (hValuePos_30:0 ≤ γ) (α:J × ((Bool × Bool) ⊕ S) → F) :
    CutWt (fun r:J × L => decide (c (r.1, .inl false) = 1))
      (wt (comapE g M E.e₄ E.e₅ c (rkId2 g M c n) · none)*(card L+3*w)-wt α*w/4 +
        γ*wt fun r:J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y,adjTop (∀ j,y (j, .inl (.inl true)) = α j)*(E.IsOpenIsConnected g M A (Sum.elim (Sum.elim c z) y)*PrA y):= by
  obtain ⟨π,h1, -⟩:= hμ.cardLeFac (g:= g) (D:= M) E.e₄ E.e₅ hn
  refine (((cutOutGtInl E.e₁ E.e₂ E.e₃ hk hValuePos_30 h h1 fun j => α (E.equivRefl J j)).midFldGt (fun (z:J × L → F) p =>
    valLtOne5 g M c (fun y => z (y,p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y,_ | _,i⟩ x x' e
    · simp only [ifPosPosEq]
      split_ifs with t
      exacts [e _ (by simp [(idealSpan16 t).2]),rfl]
    · simp only [idealSpan11]
      split_ifs with t
      exacts [e _ (by simp [t.2,comapIffSpan,t]),rfl]
  · have e1:wt (fun j => α (E.equivRefl J j)) = wt α:= card_equiv (E.equivRefl J) (by simp)
    rw [e1]
    simp [MatSrc.equivRefl,E.flag]
  · simp only [elimEqRefl,(E.equivRefl J).surjective.forall,equivEqInl,MatSrc.sEval]
end
end APF.DCB.HtTransferA
end

/- P.M49497 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 按两类分支定义inl16 -/
abbrev inl16 (x:ℕ):= (Bool × Bool) ⊕ Fin (4*x+6)
/-- 用基数定义trLePow2 -/
def trLePow2 {J R T W:Type} [Fintype J] (y:(J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c:Bool):ℕ :=
  #{p:J × Bool | y ((p.1, .inl (p.2,c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2,c)), .inl (.inl false)) = 1}
/-- 验证积满足card -/
def FlipCl (D i:ℕ) (p:AMAlgD) (x x' w s q C:ℕ):Prop:= ∀ (J smEnd:Type) [Fintype J] [Fintype smEnd] (N k τ:ℕ),
  card J ≤ N → N ≤ 2^k → card smEnd ≤ τ → 2*k ≤ τ → C*(τ+1) ≤ w →
  ∃ IsOpenIsConnected:((J × (Bool ⊕ smEnd) ⊕ J × addSg x' w) ⊕ (J × inl16 x) × ((Bool ⊕ Fin (τ+C)) ⊕ Fin w) → F) → sm3,
  sm14 (C*N*(s+w)) IsOpenIsConnected ∧ (∀ z,CoeffSupp i (i+1) (IsOpenIsConnected z) ∧ idealEqLog D (IsOpenIsConnected z) ≤ 2^(C*N*(s+w))) ∧
  ∀ c:J × (Bool ⊕ smEnd) → F,rangeRenaming (fun j k => c (j,k)) →
    FilterExp2 D i p (2*N) (N*(x*w)) (fun z:J × addSg x' w → F => adjTop (∀ a b,InlInrH (fun j k => c (j,k)) a b →
      ∀ k,z (a,k) = z (b,k))) (fun z y => IsOpenIsConnected (Sum.elim (Sum.elim c z) y)*PrA y) (fun _ y => trLePow2 y) ∧
    (∀ z y,IsOpenIsConnected (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0 →
      ∀ b,wt (fun r:J × Bool => y ((r.1, .inl (r.2,b)), .inl (.inl true))) ≤ 2*trLePow2 y b) ∧
    (∃ ρ:J × Bool × Bool → F, ∀ z y,IsOpenIsConnected (Sum.elim (Sum.elim c z) y)*PrA y ≠ 0 →
      ∀ r:J × Bool × Bool,y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α:J × inl16 x → F,CutWt (fun r:J × addSg x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true))*(x'*w/2+2*w)+N*w/q-wt α*w/4 +
        (x+1)*w*wt fun r:J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y,adjTop (∀ j,y (j, .inl (.inl true)) = α j)*(IsOpenIsConnected (Sum.elim (Sum.elim c z) y)*PrA y)
/-- 由toFun构造mapDom4 -/
private def mapDom4 (R:Type):HtTransferA.sm25 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HtTransferA.sm25 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s,none) => .inr (.inr (s,none))
    | .inr (s,some (.inl b)) => .inl (s,b)
    | .inr (s,some (.inr r)) => .inr (.inr (s,some r))
  invFun
    | .inl (s,b) => .inr (s,some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s,o)) => .inr (s,o.map .inr)
  left_inv:= by rintro (b | ⟨s,_ | b | r⟩) <;> rfl
  right_inv:= by rintro (⟨s,b⟩ | b | ⟨s,_ | r⟩) <;> rfl
omit [Val] in
/-- 化简证整数运算证MatSrc非空 -/
private lemma htTransfer5 {smEnd:Type} [Fintype smEnd] {x k τ C w:ℕ} (h1:card smEnd ≤ τ) (h2:2*k ≤ τ)
    (h3:100*(x+1) ≤ C) (h4:C+99*τ ≤ w) :
    Nonempty (HtTransferA.MatSrc smEnd (Fin (2*x+1)) (Fin (4*x+6)) (Fin (τ+C)) k (τ+1) (k+1) w):= by
  have emb:= fun (A B:Type) [Fintype A] [Fintype B] (h:card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega),emb _ _ (by simp; omega),emb _ _ (by simp; omega),emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (mapDom4 _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega),fun _ _ => rfl⟩
omit [Val] in
/-- 由单调性证C*(s+w)同时作上界 -/
private lemma cardBd144 {L:Type} [Fintype L] {x k τ a C w s:ℕ} (hL:card L ≤ x*w) (h2:2*k ≤ τ) (a1:1 ≤ a)
    (hC:C = 10^5*(x+1)*a) (w1A:C+99*τ ≤ w) :
    card (inl16 x × ((Bool ⊕ Fin (τ+C)) ⊕ Fin w))+50*a*(k+1+card (HtTransferA.sm23 (τ+1+1) L)+1) +
      1000*(s+card (HtTransferA.sm25 (Bool ⊕ Fin (2*x+1)) × HtTransferA.BtA (Bool ⊕ Fin (2*x+1)) (τ+1+1) w) +
        card (HtTransferA.sm66 (Bool ⊕ Fin (2*x+1)) k w L)+1) ≤ C*(s+w) ∧
    card (HtTransferA.sm66 (Bool ⊕ Fin (2*x+1)) k w L)+4*s ≤ C*(s+w):= by
  have C1:10^5*(x+1) ≤ C:= hC ▸ Nat.le_mul_of_pos_right _ a1
  have b1A:card (HtTransferA.sm66 (Bool ⊕ Fin (2*x+1)) k w L) ≤ 20*((x+1)*w):= by
    have:= Nat.mul_le_mul_left x (by omega:1 ≤ w)
    simp; ring_nf; omega
  have b2A:card (inl16 x × ((Bool ⊕ Fin (τ+C)) ⊕ Fin w)) ≤ 10*(x+1)*(3*w):= by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b3A:card (HtTransferA.sm25 (Bool ⊕ Fin (2*x+1)) × HtTransferA.BtA (Bool ⊕ Fin (2*x+1)) (τ+1+1) w) ≤
      10*(x+1)*(3*w):= by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b4A:k+1+card (HtTransferA.sm23 (τ+1+1) L)+1 ≤ 2*((x+1)*w):= by
    simp; ring_nf; omega
  have ptLePow:1 ≤ (x+1)*w:= Nat.mul_pos x.succ_pos (by omega)
  have phiA:= Nat.mul_le_mul_left (50*a) b4A
  have phi2:= Nat.mul_le_mul_right ((x+1)*w) a1
  have aclA:= Nat.mul_le_mul_right s (by omega:1000 ≤ C)
  have reindexFromBlocks:C*w = 10^5*(a*((x+1)*w)):= by rw [hC]; ring
  rw [mul_add C,reindexFromBlocks]
  constructor <;> linarith
omit [Val] in
/-- 用和控制乘U的积 -/
private lemma addBd20 {U n f N x x' w q:ℕ} (hq:0 < q) (hx:x' ≤ x) (h1:2*U ≤ n+2*f)
    (h2:q*(x+3)*f ≤ N):(U*(x'*w+3*w):ℝ) ≤ n*(x'*w/2+2*w)+N*w/q:= by
  rify at h1 h2 hx
  have a:(f*((x+3)*w):ℝ) ≤ N*w/q:= by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b:= mul_le_mul_of_nonneg_right h1 (by positivity:(0:ℝ) ≤ x'*w+3*w)
  have c:= mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity:(0:ℝ) ≤ n*w)]
omit [Val] in
/-- 选取C满足FlipCl -/
theorem transfer (x q:ℕ) (hq:0 < q): ∃ C, ∀ (_V:Val) (D i:ℕ) (p:AMAlgD) (x' w s:ℕ),x' ≤ x →
    AddSm D i p x x' w s → FlipCl D i p x x' w s q C:= by
  obtain ⟨Q,hQ⟩: ∃ Q,Q = q*(x+3):= ⟨_,rfl⟩
  obtain ⟨M,hM⟩: ∃ M,M = 2*Q*Q:= ⟨_,rfl⟩
  obtain ⟨a,ha⟩: ∃ a,a = 2^HtTransferA.htTransfer M:= ⟨_,rfl⟩
  have a1:1 ≤ a:= ha ▸ Nat.one_le_two_pow
  obtain ⟨C,hC⟩: ∃ C,C = 10^5*(x+1)*a:= ⟨_,rfl⟩
  refine ⟨C,fun V D i p x' w s hx ⟨A,A1,A2,BallEncardCondition,BallSigCondition,BallDifferentiableOnCondition⟩ J smEnd _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1:10^5*(x+1) ≤ C:= hC ▸ Nat.le_mul_of_pos_right _ a1
  have w1A:C+99*τ ≤ w:= by nlinarith
  have hk:= h1.trans h2
  have hn:card J < 2^(k+1):= by have:= Nat.two_pow_pos k; omega
  have hL:card (addSg x' w) ≤ x*w:= by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩:= htTransfer5 (x:= x) h3 h4 (by omega) w1A
  obtain ⟨g₀,hg₀⟩:= hM ▸ cardLtMul (J:= J) Q
  let g:ℕ → Equiv.Perm J:= fun r => if h:r < M then g₀ ⟨r,h⟩ else 1
  have hg: ∀ A B:Finset J,card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A,g r a ∈ B:= fun A B hA hB =>
    let ⟨r,hr⟩:= hg₀ A B hA hB
    ⟨r,r.2,by simpa [g] using hr⟩
  have host:HtTransferA.SmMask D i p ((x+1)*w) A:= ⟨fun b a θ y h => (BallEncardCondition b a θ y h).1,fun b a θ y h => (BallEncardCondition b a θ y h).2,
    BallSigCondition,fun a => (BallDifferentiableOnCondition a).mono (le_of_eq (by
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; ring))⟩
  have size: ∀ m,m ≤ C*(s+w) → card J*m ≤ C*N*(s+w):= fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1,s2⟩:= cardBd144 (s:= s) hL h4 a1 hC w1A
  refine ⟨E.IsOpenIsConnected g M A,sm27 (HtTransferA.smCard11 E g M A1 hk hn) (size _ (ha ▸ s1)),fun z =>
    (HtTransferA.addLeCard8 E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)),fun c hvAux => ?_⟩
  obtain ⟨μ,hμ⟩:= HtTransferA.exGrind hvAux
  refine ⟨(HtTransferA.elim34 E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL),HtTransferA.inlLeBd E g M hk hn host hμ,
    HtTransferA.elimNeInl E g M hk hn host hμ,fun α => (HtTransferA.cutGtInl2 E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have:= addBd20 hq hx (hμ.comapLeInl (g:= g) (D:= M) E.e₄ E.e₅ (HtTransferA.rkId2 g M c (k+1))) (w:= w)
    (hQ ▸ (hμ.mvPLeRk hg).trans h1)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  linarith
end
end APF.DCB
end

/- P.M14917 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
/-- 取dEqAdd为Bool ⊕ Fin (x+1) -/
abbrev dEqAdd (x:ℕ):= Bool ⊕ Fin (x+1)
/-- 取mid6为Bool×Fin (x+2) -/
abbrev mid6 (x:ℕ):= Bool × Fin (x+2)
/-- 取midMat为dEqAdd x ⊕ mid6 x -/
abbrev midMat (x:ℕ):= dEqAdd x ⊕ mid6 x
/-- 由midMat构造mat45 -/
abbrev mat45 (x w:ℕ):= midMat x ⊕ dEqAdd x × Fin w
/-- 用布尔值定义matSg -/
abbrev matSg (x w:ℕ):= Bool → (mat45 x w ⊕ (addSg x w ⊕ sm7 x w) ⊕ Bool × addSg x w → F) → sm3
/-- 按两类分支定义sm75 -/
abbrev sm75 (J T:Type) (x w:ℕ):= (J × inl16 (x+1)) × ((Bool ⊕ T) ⊕ Fin w)
/-- 定义addSgSm -/
abbrev addSgSm (J smEnd T:Type) (x w:ℕ) :=
  ∀ c:Fin (x+2),((J × (Bool ⊕ smEnd) ⊕ J × addSg c w) ⊕ sm75 J T x w → F) → sm3
variable {x w:ℕ} {J smEnd T L:Type} [Fintype J] [Fintype smEnd] [Fintype T] [Fintype L]
  (A:matSg x w) (IsOpenIsConnected:addSgSm J smEnd T x w) (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (c:J → Bool ⊕ smEnd → F)
/-- 由adjTop构造sm94 -/
def sm94 (t:Bool × L → F):sm3:= adjTop (∀ k,t (false,k) = t (true,k))
/-- 由p.2.elim构造mat23 -/
def mat23 (b:J → F) (p:J × (Bool ⊕ smEnd)):F:= p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
/-- 由p.2.elim构造finNeIsInt -/
def finNeIsInt (u:J → mat45 x w → F) (o:Option (dEqAdd x)) (p:J × ((Bool ⊕ T) ⊕ Fin w)):F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend etaleLam (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r,i)))
/-- 按条件分段定义exMatTr -/
def exMatTr (c:Bool ⊕ smEnd → F) (u:mat45 x w → F) (σ:sm7 x w → F) (y:addSg x w → F) (t:Bool × addSg x w → F):sm3 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t))*sm94 t
  else adjTop (u = 0 ∧ σ = 0)*sm94 t
/-- 定义algIndepEqZero -/
def algIndepEqZero (m:J → midMat x → F) (σ:J → sm7 x w → F) (κ:mid6 x) (y:sm75 J T x w → F):sm3 :=
  IsOpenIsConnected κ.2 (Sum.elim (Sum.elim (mat23 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1,⟨κ.2,p.2⟩)) y)
/-- 取fderivInl为(fderivE c).choose -/
def fderivInl:J → J:= (fderivE c).choose
/-- 要求c j (.inl false)=1 -/
def InlH (j:J):Prop:= c j (.inl true) = 1 → c j (.inl false) = 1
/-- 定义ElimH -/
def ElimH:Prop:= ∀ b a m θ y σ t,A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k,a j = 0 → θ (j,k) = 0) ∧ (∀ h c k,m (h,c) = 0 → σ (h,⟨c,k⟩) = 0) ∧
  (∀ h,wt (fun c => m (h,c)) ≤ 1) ∧ hvAux a ≤ 1 ∧ wt a ≤ 1+(x+1)*hvAux a
/-- 要求匹配中核对A的等式 -/
def ElimAct:Prop:= ∀ u y t t',A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
/-- 定义ActInr -/
def ActInr (act:F) (m:midMat x → F):Prop:= (act ≠ 1 → m = 0) ∧ (∀ h,wt (fun c => m (.inr (h,c))) ≤ 1) ∧
  hvAux (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1+(x+1)*hvAux fun r => m (.inl r)
omit [Val] in
/-- 推出a≠1↔a=0 -/
lemma castEqOne {a:F}:a ≠ 1 ↔ a = 0:= by revert a; decide
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 推出IsAlgInlIdCond c (fderivInl c) -/
lemma fderiv4 (h:rangeRenaming c):IsAlgInlIdCond c (fderivInl c):= (fderivE c).choose_spec h
variable {A c} {π:J → J}
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 匹配中传递π条件 -/
lemma inlCondIff (h:IsAlgInlIdCond c π) (j):π (π j) = j ∧ (π j = j → InlH c j) ∧ (π j ≠ j → (InlH c (π j) ↔ ¬ InlH c j)):= by
  have:= h j; have:= h (π j); have:= @castEqOne (c j (.inl false)); have:= @castEqOne (c (π j) (.inl false))
  grind [InlH]
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 匹配中传递c条件 -/
lemma inlE16 (h:IsAlgInlIdCond c π) {j} (n:π j ≠ j) (a:InlH c j):c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1:= by
  have:= h j; have:= h (π j); grind [InlH]
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 改写得c j (.inl true)≠1 -/
lemma inlNeOne (h:IsAlgInlIdCond c π) {j} (n:π j = j):c j (.inl true) ≠ 1:= fun o => ((h j).2.2 o).1 (by rw [n])
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 按定义得c (π j) (.inl true)=1 -/
lemma inlEqOne2 (h:IsAlgInlIdCond c π) {j} (a:c j (.inl true) = 1):c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
omit [Fintype J] [Fintype smEnd] [Fintype L] in
omit [Val] in
/-- 用量化式刻画rangeRenaming -/
lemma iffMat2 (h:IsAlgInlIdCond c π) {b:J → F} (a: ∀ j,(c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    rangeRenaming (fun j k => mat23 c b (j,k)) ∧ ∀ y:J → L → F,(∀ i j,InlInrH (fun j k => mat23 c b (j,k)) i j →
      ∀ k,y i k = y j k) ↔ ∀ i,b i = 1 → ∀ k,y i k = y (π i) k :=
  h.midFldGt _ (fun i m => ⟨not_not.1 fun o => castEqOne.2 ((a i).1 o) m,(a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
omit [Fintype L] in
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 用量化式刻画InlInrH -/
lemma iffInl (h:IsAlgInlIdCond c π) (y:J → L → F) :
    (∀ i j,InlInrH c i j → ∀ k,y i k = y j k) ↔ ∀ i,c i (.inl true) = 1 → ∀ k,y i k = y (π i) k :=
  (h.midFldGt c (fun _ a => ⟨a,inlEqOne2 h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y
omit [Val] [Fintype smEnd] in
/-- 反证得σ (h,⟨c,i⟩)=0 -/
lemma valEqZero7 (h1:ElimH A) {c:Bool ⊕ smEnd → F} {u σ y t} (h:exMatTr A c u σ y t ≠ 0) :
    ActInr (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i,u (.inl (.inl j)) = 0 → u (.inr (j,i)) = 0) ∧
    ∀ h c i,u (.inl (.inr (h,c))) = 0 → σ (h,⟨c,i⟩) = 0:= by
  have k:= fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold exMatTr at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·),(k _ h).2.2⟩,(k _ h).1,(k _ h).2.1⟩
  · have k:= k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·),k.2.2⟩,k.1,k.2.1⟩
  · obtain ⟨rfl,rfl⟩:= prodIndep (left_ne_zero_of_mul h)
    simp [ActInr,wt,hvAux,funext_iff]
omit [Fintype T] in
omit [Val] [Fintype J] [Fintype smEnd] in
/-- 逐点，把连乘化为adjTop -/
lemma etaleEqRenaming2 {u:J → mat45 x w → F} (z: ∀ j,ActInr (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i,u j (.inl (.inl r)) = 0 → u j (.inr (r,i)) = 0) :
    ∏ o,PrA (finNeIsInt etaleLam em c u o) = adjTop (rangeRenaming c ∧ ∀ j,u j = u (fderivInl c j)):= by
  simp only [PrA,prodId,Option.forall]
  refine propextExactsEq (and_assoc.trans (and_congr (by simp only [rangeRenaming,InlInrH,finNeIsInt,Sum.elim_inl,Sum.elim_inr,extendIff]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h:= fderiv4 c v
  generalize fderivInl c = π at h
  have k:= fun o a => h.midFldGt (V:= Fin w) (fun j k => finNeIsInt etaleLam em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => extendIff etaleLam (fun k => c i (.inr k)) fun k => c j (.inr k)
  have mvPA:(∀ i j,InlInrH (fun j k => finNeIsInt etaleLam em c u none (j, .inl k)) i j →
      ∀ k,finNeIsInt etaleLam em c u none (i, .inr k) = finNeIsInt etaleLam em c u none (j, .inr k)) ↔
      ∀ i k,u i (.inl k) = u (π i) (.inl k):= by
    refine ((k none fun i a => ⟨a,inlEqOne2 h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_,fun e _ => ?_⟩)
    · by_cases a:c i (.inl true) = 1
      exacts [(extendIff em _ _).1 (e a),by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (extendIff em _ _).2 e
  rw [mvPA]
  have k1A:= fun (e: ∀ i k,u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => castEqOne.2 (congrFun ((z i).1.1 o) (.inl r)) a,(e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e,H⟩ i => funext ?_,fun H => ?_⟩
  · rintro (q | ⟨r,q⟩)
    · exact e i q
    by_cases a:u i (.inl (.inl r)) = 1
    · exact ((k1A e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (castEqOne.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (castEqOne.1 a))).symm
  · have e: ∀ i k,u i (.inl k) = u (π i) (.inl k):= fun i k => congrFun (H i) _
    exact ⟨e,fun r => ⟨(k1A e r).1,((k1A e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩
omit [Fintype J] [Fintype smEnd] [Fintype L] in
omit [Val] in
/-- 用量化式刻画rangeRenaming -/
lemma iffRangeMat (h:IsAlgInlIdCond c π) {m:J → midMat x → F} (z: ∀ j,ActInr (c j (.inl true)) (m j)) (e: ∀ j,m j = m (π j))
    (κ:mid6 x):rangeRenaming (fun j k => mat23 c (fun j => m j (.inr κ)) (j,k)) ∧ ∀ y:J → L → F,
      (∀ i j,InlInrH (fun j k => mat23 c (fun j => m j (.inr κ)) (j,k)) i j → ∀ k,y i k = y j k) ↔
      ∀ i,m i (.inr κ) = 1 → ∀ k,y i k = y (π i) k :=
  iffMat2 h fun j => ⟨fun o => congrFun ((z j).1 o) _,congrFun (e j) _⟩
omit [Fintype J] [Fintype smEnd] in
omit [Val] in
/-- 用mid6刻画量化式 -/
lemma midIff2 (h:IsAlgInlIdCond c π) {m:J → midMat x → F} {σ:J → sm7 x w → F} (z: ∀ j,ActInr (c j (.inl true)) (m j))
    (z': ∀ j h c i,m j (.inr (h,c)) = 0 → σ j (h,⟨c,i⟩) = 0) (e: ∀ j,m j = m (π j)) :
    (∀ j,σ j = σ (π j)) ↔ ∀ κ:mid6 x, ∀ i j,InlInrH (fun j k => mat23 c (fun j => m j (.inr κ)) (j,k)) i j →
      ∀ k,σ i (κ.1,⟨κ.2,k⟩) = σ j (κ.1,⟨κ.2,k⟩):= by
  have k:= fun κ:mid6 x => (iffRangeMat (L:= addSg κ.2 w) h z e κ).2 fun j k => σ j (κ.1,⟨κ.2,k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _,fun H i => funext fun p => ?_⟩
  by_cases a:m i (.inr (p.1,p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (castEqOne.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (castEqOne.1 a))).symm
end
end APF.DCB.CompVal
end

/- P.M23293 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
section
variable {D i u m m':ℕ} {p:AMAlgD} {X A dualNum:Type} [Fintype A] [Fintype dualNum] {f:X → sm3} {f':X → A → sm3}
  {n:X → A → Bool → ℕ}
omit [Val] in
/-- 推出FilterExp2 D i p u m f f' n -/
lemma condNeInl (h: ∀ x,FilterExp2 D i p u m (fun _:Unit => f x) (fun _ => f' x) fun _ => n x):FilterExp2 D i p u m f f' n :=
  fun x => h x ()
omit [Val] in
/-- 验证Unit满足FilterExp2 -/
lemma constIffGt (h:FilterExp2 D i p u m f f' n) (x:X) :
    FilterExp2 D i p u m (fun _:Unit => f x) (fun _ => f' x) fun _ => n x:= fun _ => h x
omit [Val] in
/-- 化简得FilterExp2 D i p u m f f' n -/
lemma constEvalIff (h: ∀ x,f x = 0) (h': ∀ x a,f' x a = 0):FilterExp2 D i p u m f f' n :=
  ((FilterExp2.const (f:= fun _:X => 0) (m:= m) (fun _ => CoeffSupp.aevalIff) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
omit [Val] in
/-- 由同余性传递FilterExp2条件 -/
lemma addGtMul2 (h:FilterExp2 D i p u m f f' n) (M:X → sm3) (he: ∀ x,CoeffSupp 0 i (M x)) (hn: ∀ x,idealEqLog D (M x) ≤ 2^m') :
    FilterExp2 D i p u (m'+m) (fun x => M x*f x) (fun x a => M x*f' x a) n :=
  (h.comapMap (B:= Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
omit [Val] in
/-- 逐项得FilterExp2 D i p u m f f' n' -/
lemma sumExacts (h:FilterExp2 D i p u m f f' n) {n':X → A → Bool → ℕ} (e: ∀ x a,f' x a ≠ 0 → n' x a = n x a) :
    FilterExp2 D i p u m f f' n':= h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z:f' x a = 0
  exacts [by simp [z],by rw [e x a z]]
omit [Val] in
/-- 用sum4推出FilterExp2 -/
lemma inrGt4 {f':X → (A → F) → sm3} {g:X → (A → F) → Bool × dualNum → F}
    (h:FilterExp2 D i p u m f f' fun x a c => wt fun j => g x a (c,j)) :
    FilterExp2 D i p u m f (fun x (a:A ⊕ Bool × dualNum → F) =>
      adjTop ((fun q => a (.inr q)) = g x fun k => a (.inl k))*f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c,j)):= h.congr (fun _ => rfl) fun x k => by
  rw [sumEqElim]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl,Sum.elim_inr,mul_left_comm _ (adjTop (_ = g x _))]
  exact sum4 (g x a) fun b => adjTop ((fun c => wt fun j => b (c,j)) = k)*f' x a
end
section
variable {J V:Type} [Fintype J] [Fintype V] {π:J → J} {R:J → Prop}
omit [Val] in
/-- 逐项证V对积的封闭性 -/
lemma prod24 (h: ∀ j,π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G:({j // R j} → V) → sm3) (f:J → V → sm3) :
    ∑ u:J → V,G (fun j => u j)*(adjTop (∀ j,u j = u (π j)) * ∏ j,f j (u j)) =
      ∑ v:{j // R j} → V,G v * ∏ j:{j // R j},(f j (v j)*if π j = j then 1 else f (π j) (v j)):= by
  refine (sum_of_injOn (fun (v:{j // R j} → V) j => if c:R j then v ⟨j,c⟩ else v ⟨π j,by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (valEqZero9 fun e => n ⟨fun j => u j,by simp,funext fun j => by grind⟩) _)
  · rw [prod_pair h,propextExactsEq (iff_true_intro (by grind)),one4,one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end
section
variable {I I':Type} [Fintype I] [Fintype I']
omit [Val] in
/-- 将权重展开为求和 -/
lemma sum41 (a:I → F):wt a = ∑ j,if a j = 1 then 1 else 0:= card_filter ..
omit [Val] in
/-- 将wt化为和 -/
lemma inl9 (a:I ⊕ I' → F):wt a = wt (fun j => a (.inl j))+wt fun j => a (.inr j):= by
  simp only [sum41,Fintype.sum_sum_type]
omit [Val] in
/-- 将权重展开为求和 -/
lemma smMem15 (a:I × I' → F):wt a = ∑ i,wt fun j => a (i,j):= by
  simp only [sum41,Fintype.sum_prod_type]
omit [Val] in
/-- 化简证交换两重求和次序 -/
lemma sum79 (a:I → I' → F): ∑ i,wt (a i) = ∑ j,wt fun i => a i j:= by
  simp only [sum41]; exact sum_comm
omit [Val] in
/-- 化简证权重为零 -/
lemma valEqZero103:wt (fun _:I => (0:F)) = 0:= by simp [wt]
omit [Val] in
/-- 推出wt a≤card I -/
lemma eNNRealLeMul (a:I → F):wt a ≤ card I:= card_le_univ _
end
section
variable {K J T T' V:Type} [Fintype K] (e:K ⊕ T ↪ T') (detBound:J → K)
/-- 由p.2.elim构造toRHEqRank -/
def toRHEqRank (y:J × ((Bool ⊕ T) ⊕ V) → F) (p:J × ((Bool ⊕ T') ⊕ V)):F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => adjTop (κ = detBound p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
omit [Val] in
/-- 将PrA展开为连乘 -/
lemma detEqProd {I:K → Type} (ν: ∀ κ,I κ → J) (hk: ∀ κ i,detBound (ν κ i) = κ) (hi: ∀ κ,(ν κ).Injective)
    (hs: ∀ j, ∃ i,ν (detBound j) i = j) (y:J × ((Bool ⊕ T) ⊕ V) → F) :
    PrA (toRHEqRank e detBound y) = ∏ κ,PrA fun p:I κ × _ => y (ν κ p.1,p.2):= by
  have tg: ∀ i j,(∀ k,toRHEqRank e detBound y (i, .inl (.inr k)) = toRHEqRank e detBound y (j, .inl (.inr k))) ↔
      (∀ κ,(adjTop (κ = detBound i):F) = adjTop (κ = detBound j)) ∧ ∀ t,y (i, .inl (.inr t)) = y (j, .inl (.inr t)):= fun i j =>
    (extendIff e (Sum.elim (fun κ => adjTop (κ = detBound i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => adjTop (κ = detBound j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine prod6 _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl,fun _ => rfl,fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i,hi⟩:= hs j
    exact ⟨_,i,by rw [hi]; exact m,hi⟩
  · have:= ((tg _ _).1 m.2.2).1 κ
    simp only [hk,one4] at this
    exact pIff.1 this.symm
  · simp [tg,hk]
omit [Val] [Fintype K] in
/-- 用h推出CompH -/
lemma detBdGt {ι:Type} [Nonempty ι] {y:(ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h: ∀ p,CompH (y · p)) (p) :
    CompH fun z => toRHEqRank e detBound (y z) p:= by
  rcases p with ⟨j,(b | t) | v⟩
  · exact h _
  · simp only [toRHEqRank,Sum.elim_inl,Sum.elim_inr,Function.extend_def]
    refine CompH.diteTrueFalseGt (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [CompH.const (ι:= ι) (adjTop (a = detBound j)),h _]
  · exact h _
end
omit [Val] in
/-- 将PrA化为积 -/
lemma inlE36 {K K' I I' T T' V:Type} [Fintype K] [Fintype K'] (e:(K ⊕ K') ⊕ T ↪ T')
    (y:(K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F):PrA (toRHEqRank e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ,PrA fun p:I × _ => y (.inl (κ,p.1),p.2)) * ∏ κ,PrA fun p:I' × _ => y (.inr (κ,p.1),p.2):= by
  rw [detEqProd e _ (I:= Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ,i)) fun κ i => .inr (κ,i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2,rfl⟩),Fintype.prod_sum_type]
  rfl
end
end APF.DCB.CompVal
end

/- P.M33103 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w D i:ℕ} {p:AMAlgD} {J smEnd:Type} [Fintype J] [Fintype smEnd] (A:matSg x w)
/-- 验证积满足ConstSaturation -/
def AddElim (D i:ℕ) (p:AMAlgD):Prop:= ∀ (y:Bool → addSg x w → F) t,
  ConstSaturation D i p (y false = y true ∧ ∀ k,t (false,k) = t (true,k)) fun st => ∑ a,adjTop (Inl2 a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b,A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
/-- 定义maxIdealMem -/
abbrev maxIdealMem (b:Bool):mat45 x w ⊕ sm7 x w:= .inl (.inl (.inl (.inl b)))
/-- 用积定义hcoordEach -/
def hcoordEach (c:J → Bool ⊕ smEnd → F) (y:J → addSg x w → F) (t:J → Bool × addSg x w → F) (v:J → mat45 x w ⊕ sm7 x w → F):sm3 :=
  adjTop (rangeRenaming c)*(adjTop (∀ j,v j = v (fderivInl c j)) *
    ∏ j,exMatTr A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))
variable {A}
omit [Val] in
/-- 分类，把和式化为adjTop -/
lemma sumEqElim2 {R:Type} {a:Bool ⊕ R → F} (h:hvAux a ≤ 1) (k:Bool → ℕ) :
    ∑ st:amAlg,adjTop ((fun c => if st = some c then 1 else 0) = k)*adjTop (Inl2 a st) =
      (adjTop ((fun c => if a (.inl c) = 1 then 1 else 0) = k):sm3):= by
  obtain ⟨s,hs⟩: ∃ s:amAlg, ∀ c,a (.inl c) = 1 ↔ s = some c:= by
    simp only [hvAux,sum41,Fintype.sum_bool] at h
    by_cases h0:a (.inl false) = 1 <;> by_cases h1:a (.inl true) = 1
    · simp [h0,h1] at h
    exacts [⟨some false,by simp [h0,h1]⟩,⟨some true,by simp [h0,h1]⟩,⟨none,by simp [h0,h1]⟩]
  have e: ∀ st,Inl2 a st ↔ st = s:= fun st => by
    refine ⟨fun o => ?_,fun o c => by rw [o, ← propextExactsEq (hs c),aE14]⟩
    have o': ∀ c,s = some c ↔ st = some c:= fun c => by rw [← hs,o c,pIff]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl,(o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e,hs,mul_comm _ (adjTop (_ = s)),sum4]
omit [Val] in
/-- 逐项证环化简求FilterExp2的值 -/
lemma elim23 (h0:ElimAct A) (h1:ElimH A) (h2:AddElim A D i p) (y y':addSg x w → F) (t t':Bool × addSg x w → F) :
    FilterExp2 D i p 1 0 (fun _:Unit => adjTop (y = y')*sm94 t*sm94 t')
      (fun _ (v:mat45 x w ⊕ sm7 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t'))*sm94 t'))
      fun _ v c => if v (maxIdealMem c) = 1 then 1 else 0:= by
  refine (addGtMul2 (m':= 0) (FilterExp2.ackMem fun _:Unit => h2 (cond · y' y) t) (fun _ => sm94 t') (fun _ => (SignExacts.adjTop _).epA)
    fun _ => by simpa [sm94] using oneBd3 _).congr (fun _ => by simp only [sm94, ← mul11,cond]; ring) fun _ k => ?_
  simp only [sumEqElim,Sum.elim_inl,Sum.elim_inr,mul_sum,Fintype.prod_bool,cond,h0 _ _ t' t]
  simp only [sum_comm (s:= (univ:Finset amAlg))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z:A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z,mul_zero,zero_mul,sum_const_zero]
  refine (congrArg (· * _) (sumEqElim2 (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring
omit [Val] in
/-- 由单调性求FilterExp2的值 -/
lemma inl78 (t:Bool × addSg x w → F):FilterExp2 D i p 1 0 (fun _:Unit => sm94 t)
    (fun _ (v:mat45 x w ⊕ sm7 x w → F) => adjTop ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0)*sm94 t)
    fun _ v c => if v (maxIdealMem c) = 1 then 1 else 0:= by
  refine ((FilterExp2.const (f:= fun _:Unit => sm94 t) (m:= 0) (fun _ => (SignExacts.adjTop _).epA)
    fun _ => by simpa [sm94] using oneBd3 _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e: ∀ v:mat45 x w ⊕ sm7 x w → F,((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0:= fun v => by
    simp [funext_iff]
  simp only [e,mul_left_comm _ (adjTop (_ = (0:mat45 x w ⊕ sm7 x w → F))),sum4]
  simp
omit [Fintype smEnd] in
omit [Val] in
/-- 验证积满足FilterExp2 -/
lemma smId46 (h0:ElimAct A) (h1:ElimH A) (h2:AddElim A D i p) (c:J → Bool ⊕ smEnd → F) (y:J → addSg x w → F)
    (t:J → Bool × addSg x w → F) :
    FilterExp2 D i p (card J) 0 (fun _:Unit => adjTop (rangeRenaming c ∧ ∀ i j,InlInrH c i j → ∀ k,y i k = y j k) * ∏ j,sm94 (t j))
      (fun _ => hcoordEach A c y t) fun _ v b => wt fun j => v j (maxIdealMem b)*c j (.inl false):= by
  by_cases hvAux:rangeRenaming c
  swap
  · exact constEvalIff (fun _ => by simp [hvAux]) fun _ _ => by simp [hcoordEach,hvAux]
  have h:= fderiv4 c hvAux
  let f:= fun j (v:mat45 x w ⊕ sm7 x w → F) => exMatTr A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g:= fun j => adjTop (c j (.inl true) = 1 → ∀ k,y j k = y (fderivInl c j) k)*sm94 (t j)
  have one: ∀ j:{j // InlH c j},FilterExp2 D i p 1 0 (fun _:Unit => g j*if fderivInl c j = j then 1 else g (fderivInl c j))
      (fun _ v => f j v*if fderivInl c j = j then 1 else f (fderivInl c j) v)
      fun _ v b => if v (maxIdealMem b) = 1 then 1 else 0:= fun ⟨j,a⟩ => by
    by_cases n:fderivInl c j = j
    · simpa only [f,g,exMatTr,n,inlNeOne h n,ite_true,ite_false,mul_one,false_imp_iff,one4,one_mul]
        using inl78 (t j)
    · have k:= inlE16 h n a
      refine (elim23 h0 h1 h2 (y j) (y (fderivInl c j)) (t j) (t (fderivInl c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g,n,k,ite_false,true_imp_iff,(h j).1, ← funext_iff (f:= y _)]
        by_cases e:y j = y (fderivInl c j) <;> simp [e]
      · simp only [f,exMatTr,n,k,ite_true,ite_false]
  refine sumExacts (n:= fun _ v b => ∑ j:{j // InlH c j},if v j (maxIdealMem b) = 1 then 1 else 0)
    (((FilterExp2.inlMemInr one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [propextExactsEq (and_iff_right hvAux),iffInl h, ← prodId, ← prod_mul_distrib,prod_pair (inlCondIff h)]
  · simp only [hcoordEach,hvAux,one4,one_mul]
    exact prod24 (inlCondIff h) (fun v:{j // InlH c j} → mat45 x w ⊕ sm7 x w → F =>
      adjTop ((fun b => ∑ j,if v j (maxIdealMem b) = 1 then 1 else 0) = k)) f
  · have z:= fun j => (valEqZero7 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (InlH c)) (by simp) fun j => if v j (maxIdealMem b) = 1 then 1 else 0,sum_filter,
      sum41]
    refine sum_congr rfl fun j _ => ?_
    by_cases a:v j (maxIdealMem b) = 1
    · have:= not_not.1 fun o => castEqOne.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a,InlH,this]
    · simp [castEqOne.1 a]
end
end APF.DCB.CompVal
end

/- P.M59966 -/
section
namespace APF.DCB.CompVal
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val]
variable {x w D i s u m:ℕ} {p:AMAlgD} {J smEnd T:Type} [Fintype J] [Fintype smEnd] [Fintype T]
  (A:matSg x w) (IsOpenIsConnected:addSgSm J smEnd T x w) (etaleLam:smEnd ↪ T) (em:midMat x ↪ Fin w) (c:J → Bool ⊕ smEnd → F)
  (y:J → addSg x w → F) (t:J → Bool × addSg x w → F)
/-- 用连乘定义poly2 -/
def poly2 (u:J → mat45 x w → F) (σ:J → sm7 x w → F):sm3:= ∏ j,exMatTr A (c j) (u j) (σ j) (y j) (t j)
/-- 用积定义InjCat -/
def InjCat (u:J → mat45 x w → F) (σ:J → sm7 x w → F) (Y:mid6 x → sm75 J T x w → F):sm3 :=
  poly2 A c y t u σ * ∏ κ,algIndepEqZero IsOpenIsConnected c (fun j k => u j (.inl k)) σ κ (Y κ)
/-- 用积定义IsLeftH -/
def IsLeftH (u:J → mat45 x w → F) (Y:mid6 x → sm75 J T x w → F):sm3:= (∏ o,PrA (finNeIsInt etaleLam em c u o)) * ∏ κ,PrA (Y κ)
/-- 验证匹配的rangeRenaming -/
def RangeSg (D i:ℕ) (p:AMAlgD) (u m:ℕ):Prop:= ∀ (κ:Fin (x+2)) (c:J × (Bool ⊕ smEnd) → F),
  rangeRenaming (fun j k => c (j,k)) → FilterExp2 D i p u m
    (fun z:J × addSg κ w → F => adjTop (∀ a b,InlInrH (fun j k => c (j,k)) a b → ∀ k,z (a,k) = z (b,k)))
    (fun z y => IsOpenIsConnected κ (Sum.elim (Sum.elim c z) y)*PrA y) fun _ y => trLePow2 y
variable {A c y t}
omit [Val] [Fintype smEnd] in
/-- 推出σ j (h,⟨c,i⟩)=0 -/
lemma valEqZero219 (h1:ElimH A) {u σ} (h:poly2 A c y t u σ ≠ 0) (j:J) :
    ActInr (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i,u j (.inl (.inl r)) = 0 → u j (.inr (r,i)) = 0) ∧
    ∀ h c i,u j (.inl (.inr (h,c))) = 0 → σ j (h,⟨c,i⟩) = 0 :=
  valEqZero7 h1 (prod_ne_zero_iff.1 h j (mem_univ _))
omit [Fintype T] in
omit [Val] [Fintype smEnd] in
/-- 分类证环化简核对InjCat条件 -/
lemma etaleEqRenaming (h1:ElimH A) (u σ Y):InjCat A IsOpenIsConnected c y t u σ Y*IsLeftH etaleLam em c u Y =
    adjTop (rangeRenaming c ∧ ∀ j,u j = u (fderivInl c j))*poly2 A c y t u σ *
      ∏ κ,algIndepEqZero IsOpenIsConnected c (fun j k => u j (.inl k)) σ κ (Y κ)*PrA (Y κ):= by
  by_cases z:poly2 A c y t u σ = 0
  · simp [InjCat,z]
  rw [InjCat,IsLeftH,etaleEqRenaming2 etaleLam em fun j => ⟨(valEqZero219 h1 z j).1,(valEqZero219 h1 z j).2.1⟩,prod_mul_distrib]
  ring
omit [Val] in
/-- 推出idealEqLog D (a*adjTop q)≤r -/
lemma mulLeR3 {a:sm3} {r:ℝ} (h:idealEqLog D a ≤ r) (q:Prop):idealEqLog D (a*adjTop q) ≤ r :=
  mulLeCard.trans ((mul_le_of_le_one_right (valNN ..) (oneBd3 q)).trans h)
omit [Val] in
/-- 用2^(card I*n)控制连乘 -/
lemma prodLeCard2 {I:Type} [Fintype I] {f:I → sm3} {n:ℕ} (h: ∀ j,idealEqLog D (f j) ≤ 2^n) :
    idealEqLog D (∏ j,f j) ≤ 2^(card I*n) :=
  (prodBd ..).trans ((prod_le_prod₀ (fun _ _ => valNN ..) fun j _ => h j).trans_eq (by
    rw [prod_const,card_univ, ← pow_mul,mul_comm]))
omit [Fintype smEnd] in
omit [Val] in
/-- 分类证CoeffSupp对幂的封闭性 -/
lemma polyLeCard4 (hA: ∀ b y,CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s)) (u σ) :
    CoeffSupp i (i+1) (poly2 A c y t u σ) ∧ idealEqLog D (poly2 A c y t u σ) ≤ 2^(card J*(2*s)):= by
  refine ⟨CoeffSupp.inlMemInr fun j _ => ?_,prodLeCard2 fun j => ?_⟩ <;> unfold exMatTr sm94 <;> split_ifs
  exacts [(hA ..).1,(hA ..).1.mul (SignExacts.adjTop _).epA,(SignExacts.adjTop _).epA.mul (SignExacts.adjTop _).epA,(hA ..).2,
    mulLeR3 (hA ..).2 _,mulLeR3 ((oneBd3 _).trans (one_le_pow₀ one_le_two)) _]
omit [Fintype smEnd] in
omit [Val] in
/-- 用constEvalIff推出FilterExp2 -/
lemma rangeRenamingGt (h1:ElimH A) (hA: ∀ b y,CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s))
    (h3:RangeSg IsOpenIsConnected D (i+1) p u m) (U:J → mat45 x w → F) (σ:J → sm7 x w → F) :
    FilterExp2 D (i+1) p (card (mid6 x)*u) (card J*(2*s)+card (mid6 x)*m)
      (fun _:Unit => adjTop (rangeRenaming c ∧ ∀ j,U j = U (fderivInl c j))*poly2 A c y t U σ*adjTop (∀ j,σ j = σ (fderivInl c j)))
      (fun _ (Y:mid6 x → sm75 J T x w → F) => adjTop (rangeRenaming c ∧ ∀ j,U j = U (fderivInl c j))*poly2 A c y t U σ *
        ∏ κ,algIndepEqZero IsOpenIsConnected c (fun j k => U j (.inl k)) σ κ (Y κ)*PrA (Y κ)) fun _ Y b => ∑ κ,trLePow2 (Y κ) b:= by
  by_cases z:adjTop (rangeRenaming c ∧ ∀ j,U j = U (fderivInl c j))*poly2 A c y t U σ = 0
  · exact constEvalIff (fun _ => by rw [z,zero_mul]) fun _ _ => by rw [z,zero_mul]
  obtain ⟨hvAux,e⟩:= prodIndep (left_ne_zero_of_mul z)
  have z:= valEqZero219 h1 (right_ne_zero_of_mul z)
  have h:= fderiv4 c hvAux
  have e': ∀ j,(fun k => U j (.inl k)) = fun k => U (fderivInl c j) (.inl k):= fun j => by rw [← e j]
  have k:= FilterExp2.inlMemInr fun κ:mid6 x => constIffGt
    (h3 κ.2 _ (iffRangeMat (L:= Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1,⟨κ.2,q.2⟩)
  refine (addGtMul2 k (fun _ => adjTop (rangeRenaming c ∧ ∀ j,U j = U (fderivInl c j))*poly2 A c y t U σ)
    (fun _ => (SignExacts.adjTop _).epA.mul ((polyLeCard4 hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (poly2 A c y t U σ) _ ▸ mulLeR3 (polyLeCard4 hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prodId,midIff2 h (fun j => (z j).1) (fun j => (z j).2.2) e']
omit [Fintype smEnd] in
omit [Val] in
/-- 由同余性验证FilterExp2 -/
lemma cardGtSum (h1:ElimH A) (hA: ∀ b y,CoeffSupp i (i+1) (A b y) ∧ idealEqLog D (A b y) ≤ 2^(2*s))
    (h3:RangeSg IsOpenIsConnected D (i+1) p u m) (v:J → mat45 x w ⊕ sm7 x w → F) :
    FilterExp2 D (i+1) p (card (mid6 x)*u) (card J*(2*s)+card (mid6 x)*m) (fun _:Unit => hcoordEach A c y t v)
      (fun _ Y => InjCat A IsOpenIsConnected c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        IsLeftH etaleLam em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ,trLePow2 (Y κ) b:= by
  have e:hcoordEach A c y t v = adjTop (rangeRenaming c ∧ ∀ j,(fun k => v j (.inl k)) = fun k => v (fderivInl c j) (.inl k)) *
      poly2 A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      adjTop (∀ j,(fun k => v j (.inr k)) = fun k => v (fderivInl c j) (.inr k)):= by
    rw [mul_right_comm,mul11,hcoordEach, ← mul_assoc,mul11]
    refine congrArg (· * _) (propextExactsEq ?_)
    simp only [funext_iff,Sum.forall (α:= mat45 x w),forall_and,and_assoc]
  simp only [e,etaleEqRenaming IsOpenIsConnected etaleLam em h1]
  exact rangeRenamingGt IsOpenIsConnected h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)
end
end APF.DCB.CompVal
end

/- P.M00904 -/
section
namespace APF.DCB.LevelRed
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType74实例 -/
local instance gi584x15x0:projectionType74 @Val.aevalEqZero_2:= @Val.aevalEqZero_2
variable {R N ι B:Type} [Fintype ι] [Fintype B] {M S c c':ℕ} {ν:(R → F) → N}
/-- 由单调性传递psIdl条件 -/
lemma psIdl.cardGtSum4 (h:psIdl M S ν) (r:ι → B → R) (f:ι → N → (B → F) → ℕ) (w:ℕ)
    (hw: ∀ n (b:ι → B → F), ∑ j,f j n (b j) < 2^(w+1)) :
    psIdl (2^(w+1)) (S+400*(card ι+1)*(2^card B*M)*2^(w+1)) fun ω =>
            ∑ j,f j (ν ω) fun b => ω (r j b):= by
  obtain ⟨I,_,μ,d,hI,hν,hμ⟩:= h
  have hf: ∀ j n t,f j n t < 2^(w+1):= fun j n t =>
    (single_le_sum (f:= fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w+1),inferInstance,fun ω => valLeOne _ (∑ j,f j (ν ω) fun b => ω (r j b)),fldNorm,by simp,
    fun ω => (kId (hw _ _)).symm, ?_⟩
  have rangeUnion:= smGt fun j:ι => smCard3 (K:= B ⊕ I ⊕ Fin (w+1))
    (g:= fun (x:((R ⊕ Fin (w+1)) ⊕ I) ⊕ ι × Fin (w+1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => CompH.exHt _)
    fun u => adjTop (fldNorm (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k:= sm4.use (g:= fun (x:R ⊕ Fin (w+1) → F) => μ fun i => x (.inl i)) (smGt5 hμ (Sum.map Sum.inl id))
    (smGt13 (G:= ι) (v:= fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p:= fun x v => fldNorm (fun i => x (.inl (.inr i))) = ∑ j,v j) (fun _ _ => hf _ _ _) rangeUnion
      (smGtSum (fun _ _ => CompH.exHt _) fun _ => CompH.exHt _))
  refine sm40 (sm27 k ?_) fun x => propextExactsEq ?_
  · have h1:card I < 2^card I:= Nat.lt_two_pow_self
    have h2:w+1 < 2^(w+1):= Nat.lt_two_pow_self
    have h0:0 < 2^card B:= by positivity
    simp only [Fintype.card_sum,Fintype.card_fin,pow_add 2 (card B),pow_add 2 (card I)]
    generalize 2^(w+1) = t at *
    have hM:M ≤ 2^card B*M:= Nat.le_mul_of_pos_left _ h0
    have h5:2^card B*(2^card I*t) ≤ 2^card B*M*t:= by rw [mul_assoc]; gcongr
    generalize 2^card B*(2^card I*t) = u at *
    generalize 2^card B*M = M' at *
    have h3:t ≤ M'*t:= Nat.le_mul_of_pos_left _ (by omega)
    have h4:M' ≤ M'*t:= Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400*_)]
    generalize M'*t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5,Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl,Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ kId (hw _ _),aId2⟩
variable {z:ℕ} [hz:Fact (2 ≤ z)] {Γ:RealDep (Fin z) z}
/-- 由单调性传递MonoH条件 -/
lemma MonoH.cardGt12 (h:MonoH Γ c ν) (r:ι → B → R) (p:ι → N → (B → F) → Prop) (hι:sr5 z c' ι) :
    MonoH Γ (2*c+2*c'+card B+410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)}:= by
  simp only [card_filter]
  have h0:0 < z^c':= powBd46 (c:= 0) zero_le
  have k:2^(Nat.log 2 (z^c')+1) ≤ 2*z^c':= by have:= Nat.pow_log_le_self 2 h0.ne'; omega
  have k':2^(Nat.log 2 (z^c')+1) ≤ z^(2+c'):= k.trans (castMat2 (aLePow3 2) le_rfl)
  have hB:2^card B ≤ z^card B:= Nat.pow_le_pow_left hz.out _
  refine (psIdl.cardGtSum4 h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z^c')) fun n b => ?_).mono
    (k'.trans (powBd46 (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (addBd80 le_rfl ((castMat2 (castMat2 (castMat2 (aLePow3 400) (addLePow4 hι (powBd46 (c:= 0) le_rfl))) (castMat2 hB le_rfl)) k').trans
      powBd79)).trans (powBdLe (by omega))
/-- 验证二进循环的MonoH -/
lemma MonoH.cardGt9 (r:B → R):MonoH Γ (card B*414+412) fun ω b => ω (r b):= MonoH.prodSubms fun b => MonoH.sub8 (r b)
end
end APF.DCB.LevelRed
end

/- P.M67288 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.PosIsBdd
variable {B A A':Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R:Set EuPl} {G:ℝ} {F:Flat} {ψ:FamNode R B G}
/-- 改写得F.g y=sinA (Set.range y) -/
theorem range20 (F:Flat) (y:A → EuPl):F.g y = sinA (Set.range y):= by
  rw [← vleftEqRange]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [TensVal.g,F.const _ _ fun u => hA.elim u,zero_div,Subsingleton.elim y fun _ => 0,vleftEqZero]
  · exact F.vleftE y
/-- 逐点得ψ.I b pos≤ψ.I b pos' -/
theorem posBd10 (ψ:FamNode R B G) (b:B) {pos:A → R} {pos':A' → R} (h:Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos':= by
  choose f hf using fun a => h ⟨a,rfl⟩
  have:= ψ.posBd4 b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this
section
variable (hG:0 < G) (h:ψ.StrictDer F.toTensVal Subtype.val id)
include hG h
/-- 用和控制ψ.I b pos' -/
private theorem posBd8 [Nonempty A] (b:B) (pos:A → R) (q:R) {pos':A' → R}
    (hp:Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (sinA (Subtype.val '' insert q (Set.range pos))-sinA (Subtype.val '' Set.range pos)):= by
  have ht:= ψ.elimLePos hG (F:= F.toTensVal.comapSm Subtype.val) (fun T y => h T y) b pos q
  have hr:Set.range (fun o:Option A => o.elim q pos) = insert q (Set.range pos):= by
    ext p
    simp [Option.exists,eq_comm]
  rw [TensVal.comapSm18,TensVal.comapSm18,range20,range20,Set.range_comp,Set.range_comp,hr] at ht
  exact (posBd10 ψ b (hp.trans hr.ge)).trans ht
/-- 用和控制ψ.I b pos -/
private theorem rangeLePos [Nonempty A'] (b:B) (pos':A' → R) (Z:Finset R) :
    ∀ (A:Type) [Fintype A] [DecidableEq A] (pos:A → R),Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos'+(sinA (Subtype.val '' (Set.range pos' ∪ Z))-sinA (Subtype.val '' Set.range pos')):= by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using posBd10 ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let elimPos_10:A' ⊕ Z → R:= Sum.elim pos' Subtype.val
    have hr:Set.range elimPos_10 = Set.range pos' ∪ Z:= by
      rw [Set.Sum.elim_range,Subtype.range_val]
    rw [coe_insert,Set.union_insert] at hp ⊢
    have h1:= posBd8 hG h b elimPos_10 q (hr ▸ hp)
    have h2:= ih _ elimPos_10 hr.le
    rw [hr] at h1
    linarith
/-- 用和控制ψ.I b pos -/
theorem posBd6 [Nonempty A'] (b:B) {K:Set EuPl} (hK:Bornology.IsBounded K) (pos:A → R)
    (hp: ∀ a,(pos a:EuPl) ∈ K) (pos':A' → R) (hp': ∀ a,(pos' a:EuPl) ∈ K) :
    ψ.I b pos ≤ sinA K+(ψ.I b pos'-sinA (Set.range (Subtype.val ∘ pos'))):= by
  classical
  have h1:= rangeLePos hG h b pos' (univ.image pos) A pos (by simp)
  have h2:sinA (Subtype.val '' (Set.range pos' ∪ (univ.image pos:Finset R))) ≤ sinA K:= by
    refine eqEmptyNonnegLe ?_ hK
    rintro _ ⟨p,⟨a,rfl⟩ | hp₀,rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩:= mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith
/-- 用基数控制ψ.I b pos -/
theorem posBd7 (b:B) (pos pos':A → R) {δ:ℝ} (hd: ∀ a,dist (pos a:EuPl) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos'+Fintype.card A*δ:= by
  have hm:= ψ.posBd2 hG (F:= F.toTensVal.comapSm Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [TensVal.comapSm4,F.d_eq_dist,dist_comm]
  exact hd a
end
end APF.FlatR.PosIsBdd
end
end
