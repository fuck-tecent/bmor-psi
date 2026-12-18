import Conjectures.Goldbach.AlreadRationalRadical.MeasureExtension
import Conjectures.Goldbach.AlreadRationalRadical.LabelledTensors
import Conjectures.Goldbach.AlreadRationalRadical.JointRankEstimates

/-! 研究可测集合的格值表示，说明原像和序理想如何产生相应的格元素。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType14 {T:Sort*} (_:T) := T

/- P.M20904 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F
section One
variable {L:Type*} [CRL L]
/-- 分情形得‖p‖^2≤p.1^2+p.2^2 -/
theorem normLeCard4 (p:ℝ × ℝ): ‖p‖ ^ 2 ≤ p.1^2+p.2^2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |p.1| |p.2| with h | h
  · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg p.1]
  · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg p.2]
/-- 改写得p.1^2+p.2^2≤2*‖p‖^2 -/
theorem powLeNorm (p:ℝ × ℝ):p.1^2+p.2^2 ≤ 2 * ‖p‖ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  linarith
/-- 由单调性证rankMeas可积 -/
theorem intgGtNorm4 (x y:L2F L):Integrable (fun p:ℝ × ℝ => ‖p‖ ^ 2) (rankMeas x y) :=
  ((memGtMes x y).integrable_sq.add (memGtMes2 x y).integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (normLeCard4 p))
/-- 分情形时用和控制积分 -/
theorem intgLeDist (x y:L2F L) (A:ℝ≥0) :
    ∫ p, evalA2 A p ∂rankMeas x y ≤ dist x (x.truncate A)^2+dist y (y.truncate A)^2 := by
  have cont := contEval (E := ℝ) A
  have revA := intgEval (intgGtNorm2 x) A
  have hIntegrableEqInt := intgEval (intgGtNorm2 y) A
  rw [distEqEval, distEqEval]
  rw [← mapMes x y] at revA ⊢
  rw [← mapsndMes x y] at hIntegrableEqInt ⊢
  have hCompMs := revA.comp_measurable measurable_fst
  have hCompMs2 := hIntegrableEqInt.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable cont.aestronglyMeasurable]
  refine (integral_mono (intgEval (intgGtNorm4 x y) A) (hCompMs.add hCompMs2) fun p => ?_).trans_eq
    (integral_add hCompMs hCompMs2)
  simp only [evalA2, Pi.add_apply, Function.comp_apply, Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg (max (‖p.1‖ - A) 0)]
  · rw [max_eq_left h]; linarith [sq_nonneg (max (‖p.2‖ - A) 0)]
end One
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
  (U:CRL.UFProd 𝒰 L N) {x y: ∀ i, L2F (L i)}
/-- 选取A控制积分 -/
theorem FilterDist.filterBd7 (hx:FilterDist 𝒰 x) (hy:FilterDist 𝒰 y) (ε:ℝ) (hε:0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰:Filter I), ∫ p, evalA2 A p ∂rankMeas (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.evalEqZero hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i hi => (intgLeDist _ _ A).trans ?_⟩
  linarith [pow_le_pow_left₀ dist_nonneg hi.1 2, pow_le_pow_left₀ dist_nonneg hi.2 2, Real.sq_sqrt (half_pos hε).le]
/-- 将(x i).step a代入U.cls -/
def clsStep (x: ∀ i, L2F (L i)) (a:ℝ):N := U.cls fun i => (x i).step a
/-- 用下确界定义iioStep -/
def iioStep (x: ∀ i, L2F (L i)) (a:ℝ):N := ⨅ b ∈ Iio a, clsStep U x b
/-- 由单调性证clsStep U x反单调 -/
theorem antitoneClsStep (x: ∀ i, L2F (L i)):Antitone (clsStep U x) :=
  fun _ _ h => OrderHomClass.mono U.cls fun i => (x i).anti h
/-- iioStep U x反单调 -/
theorem antitone20 (x: ∀ i, L2F (L i)):Antitone (iioStep U x) :=
  fun _ _ h => biInf_mono (Iio_subset_Iio h)
/-- 推出iioStep U x a≤clsStep U x b -/
theorem clsBd (x: ∀ i, L2F (L i)) {a b:ℝ} (h:b < a):iioStep U x a ≤ clsStep U x b :=
  biInf_le _ (mem_Iio.2 h)
/-- 由jointIci推得tendstoGtReal6 -/
theorem tendstoGtReal6 (x y: ∀ i, L2F (L i)) (a b:ℝ) :
    Tendsto (fun i => (rankMeas (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰 (𝓝 (val (clsStep U x a ⊓ clsStep U y b))) := by
  simp only [jointIci, clsStep, ← map_inf U.cls]
  exact U.tendstoGtTop8 _
/-- 用外延性，把γ.real化为val -/
theorem real11 {γ:Measure (ℝ × ℝ)} [IsFiniteMeasure γ] (h:ContTendsto (fun i => rankMeas (x i) (y i)) 𝒰 γ)
    (a b:ℝ):γ.real (Ici a ×ˢ Ici b) = val (iioStep U x a ⊓ iioStep U y b) := by
  have pos: ∀ n:ℕ, (0:ℝ) < 1/(n+1) := fun n => Nat.one_div_pos_of_nat
  have sFinA: ∀ c:ℝ, Monotone fun n:ℕ => c-1/((n:ℝ)+1) := fun c m n hmn =>
    sub_le_sub_left (Nat.one_div_le_one_div hmn) c
  have step: ∀ {a b a' b':ℝ}, a' < a → b' < b → val (clsStep U x a ⊓ clsStep U y b) ≤ γ.real (Ici a' ×ˢ Ici b') ∧
      γ.real (Ici a ×ˢ Ici b) ≤ val (clsStep U x a' ⊓ clsStep U y b') := fun {a b a' b'} ha hb => by
    have sub:Ioi a' ×ˢ Ioi b' ⊆ Ici a' ×ˢ Ici b' := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
    have key := h.realLeV (F := Ici a ×ˢ Ici b) (G := Ioi a' ×ˢ Ioi b') (isClosed_Ici.prod isClosed_Ici)
      (isOpen_Ioi.prod isOpen_Ioi) (prod_mono (Ici_subset_Ioi.2 ha) (Ici_subset_Ioi.2 hb))
    refine ⟨(key.1 _ (tendstoGtReal6 U x y a b)).trans (measureReal_mono sub), ?_⟩
    exact key.2 _ _ (tendstoGtReal6 U x y a' b') fun i => measureReal_mono sub
  refine le_antisymm ?_ ?_
  · have lim := CRL.tendstoGtTop6 (a := fun n:ℕ => clsStep U x (a-1/(n+1)) ⊓ clsStep U y (b-1/(n+1)))
      fun m n hmn => inf_le_inf (antitoneClsStep U x (sFinA a hmn)) (antitoneClsStep U y (sFinA b hmn))
    rw [iInf_inf_eq, ← iioEqAdd (antitoneClsStep U x), ← iioEqAdd (antitoneClsStep U y)] at lim
    exact ge_of_tendsto' lim fun n => (step (sub_lt_self a (pos n)) (sub_lt_self b (pos n))).2
  · have lim := tendsto_measure_iInter_atTop (μ := γ)
      (s := fun n:ℕ => Ici (a-1/((n:ℝ)+1)) ×ˢ Ici (b-1/((n:ℝ)+1)))
      (fun n => (measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet)
      (fun m n hmn => prod_mono (Ici_subset_Ici.2 (sFinA a hmn)) (Ici_subset_Ici.2 (sFinA b hmn))) ⟨0, measure_ne_top _ _⟩
    have meet: ∀ c:ℝ, ⋂ n:ℕ, Ici (c-1/((n:ℝ)+1)) = Ici c := fun c =>
      (iioEqAdd (s := fun c:ℝ => Ici c) (fun _ _ => Ici_subset_Ici.2) c).symm.trans <| by
        ext t; simpa using ⟨fun h => le_of_forall_lt_imp_le_of_dense h, fun h b hb => hb.le.trans h⟩
    have both: ⋂ n:ℕ, Ici (a-1/((n:ℝ)+1)) ×ˢ Ici (b-1/((n:ℝ)+1)) = Ici a ×ˢ Ici b := by
      simp only [Set.prod_eq, iInter_inter_distrib, ← preimage_iInter, meet]
    rw [both] at lim
    refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim) fun n => ?_
    obtain ⟨a', h₁, h₂⟩ := exists_between (sub_lt_self a (pos n))
    obtain ⟨b', h₃, h₄⟩ := exists_between (sub_lt_self b (pos n))
    exact (RLat.strictMonotoneLe (inf_le_inf (clsBd U x h₂) (clsBd U y h₄))).trans (step h₁ h₃).1
include U in
/-- 选取γ满足ContTendsto -/
theorem isFinGtIntg (hx:FilterDist 𝒰 x) (hy:FilterDist 𝒰 y): ∃ γ:Measure (ℝ × ℝ), ∃ _:IsFiniteMeasure γ,
    ContTendsto (fun i => rankMeas (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := hx.filterBd7 hy 1 one_pos
  have hM: ∀ᶠ i in (𝒰:Filter I), ∫ p, ‖p‖ ^ 2 ∂rankMeas (x i) (y i) ≤ 2*A^2*C+2 := by
    filter_upwards [hC, hA] with i h₁ h₂
    have := intLeReal2 (intgGtNorm4 (x i) (y i)) A
    rw [mesId5] at this
    nlinarith [sq_nonneg A]
  obtain ⟨γ, fin, hγ⟩ := exMesIsMes 𝒰 (fun i => rankMeas (x i) (y i)) (fun i => intgGtNorm4 _ _)
    (hC.mono fun i hi => (mesId5 _ _).trans_le hi) hM
  exact ⟨γ, fin, hγ, (hγ.tailLeReal (by fun_prop) (fun p => sq_nonneg _)
    (fun i => intgGtNorm4 _ _) hM).1⟩
/-- 用外延性得IsL2Fil (iioStep U x) -/
theorem intMs (hx:FilterDist 𝒰 x):IsL2Fil (iioStep U x) := by
  obtain ⟨γ, _, hγ, int⟩ := isFinGtIntg U hx hx
  have hm:Measurable fun p:ℝ × ℝ => min p.1 p.2 := by fun_prop
  refine antitoneAnti (antitone20 U x) (iio3 _) (μ := γ.map fun p => min p.1 p.2) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iioStep U x a), ← real11 U hγ]
    congr 1
    ext p
    simp [Prod.le_def]
  · have lim := hγ (fun _ => 1) continuous_const 1 fun _ => abs_one.le
    simp only [integral_const, mesId5, smul_eq_mul, mul_one] at lim
    rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ]
    exact tendsto_nhds_unique lim U.tendstoGtLam4
  · refine (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (intg4 int (K := 0) (K' := 2)
      (by fun_prop) fun p => ?_)
    rw [Function.comp_apply, abs_of_nonneg (sq_nonneg _), zero_add]
    refine le_trans ?_ (powLeNorm p)
    rcases min_choice p.1 p.2 with h | h <;> rw [h] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]
/-- 要求StepIci含lamGt及阶梯值 -/
structure StepIci (x: ∀ i, L2F (L i)) (z:L2F N):Prop where
  lamGt:FilterDist 𝒰 x
  step: ∀ a, z.step a = iioStep U x a
/-- 按定义得∃z,StepIci U x z -/
theorem exIntMs (hx:FilterDist 𝒰 x): ∃ z, StepIci U x z := ⟨.ofIsFil _ (intMs U hx), hx, fun _ => rfl⟩
variable {U} {z w:L2F N}
/-- 逐点得z=w -/
theorem StepIci.isomorphicA (h:StepIci U x z) (h':StepIci U x w):z = w :=
  L2F.ext (funext fun a => (h.step a).trans (h'.step a).symm)
/-- 证明积分的收敛性 -/
theorem StepIci.tendstoGtIntg (hx:StepIci U x z) (hy:StepIci U y w) {f:ℝ × ℝ → ℝ} (hf:Continuous f) {C:ℝ}
    (hC: ∀ p, |f p| ≤ C*(1+p.1^2+p.2^2)) :
    Tendsto (fun i => ∫ p, f p ∂rankMeas (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂rankMeas z w)) := by
  obtain ⟨γ, _, hγ, int⟩ := isFinGtIntg U hx.lamGt hy.lamGt
  have hC0Aux:0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  rw [mesE z w fun a b => by rw [real11 U hγ, hx.step, hy.step]]
  refine hγ.tendstoGtInt2 (fun i => intgGtNorm4 _ _) int (hx.lamGt.filterBd7 hy.lamGt) hf (K := 2*C)
    fun p => (hC p).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (powLeNorm p) hC0Aux]
end APF.AemeasurableFst
end
end

/- P.M96917 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F
section One
variable {L:Type*} [CRL L]
/-- 由mapMes推得intEqMes -/
theorem intEqMes (x:L2F L) {f:ℝ → ℝ} (hf:Continuous f): ∫ a, f a ∂x.rankMes = ∫ p, f p.1 ∂rankMeas x x := by
  rw [← mapMes x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
/-- 化简得PrimesPmin id -/
theorem monotoneE:PrimesPmin id := ⟨monotone_id, 1, fun a => by simp⟩
/-- 构造PrimesPmin所需见证 -/
theorem mulGt9 (t:ℝ≥0):PrimesPmin fun a => t*a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩
/-- 构造PrimesPmin所需见证 -/
theorem maxGt4 (A:ℝ≥0):PrimesPmin fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h: |max (-(A:ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩
/-- 以积分表示距离平方 -/
theorem distEqMes2 {φ:ℝ → ℝ} (h:PrimesPmin φ) (x y:L2F L) :
    dist (comp φ h x) y^2 = ∫ p, (φ p.1-p.2)^2 ∂rankMeas x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← monotoneEqX monotoneE y]
  rw [distsub, mes10, integral_map (by fun_prop) (by fun_prop)]
  rfl
/-- 用配对展开半径平方 -/
theorem powEqMat4 (x y:L2F L):radius (APF.RMA.box x y)^2 = cPair (APF.RMA.box x y) x+cPair (APF.RMA.box x y) y := by
  have h₁ := dist4 x y
  have h₂ := dist4 y x
  rw [boxMidEqL y x] at h₂
  rw [cPair, cPair, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
  {U:CRL.UFProd 𝒰 L N} {x y: ∀ i, L2F (L i)} {z w:L2F N}
namespace StepIci
/-- 证明积分的收敛性 -/
theorem tendstoGtInt3 (hx:StepIci U x z) {f:ℝ → ℝ} (hf:Continuous f) {C:ℝ} (hC: ∀ a, |f a| ≤ C*(1+a^2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).rankMes) 𝒰 (𝓝 (∫ a, f a ∂z.rankMes)) := by
  have hC0Aux:0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [intEqMes _ hf]
  exact hx.tendstoGtIntg hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC0Aux)
/-- 由tendstoGtIntg推得tendstoGtLim -/
theorem tendstoGtLim (hx:StepIci U x z) (hy:StepIci U y w):Tendsto (fun i => cPair (x i) (y i)) 𝒰 (𝓝 (cPair z w)) := by
  simp only [lowE]
  refine hx.tendstoGtIntg hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1+p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1-p.2), sq_nonneg p.1, sq_nonneg p.2]
/-- 由matEqPow推得tendstoGtLam -/
theorem tendstoGtLam (hx:StepIci U x z):Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius z)) := by
  simpa only [matEqPow, Real.sqrt_sq (valNN _)] using (hx.tendstoGtLim hx).sqrt
/-- 由matEqPow推得tendstoGtDist -/
theorem tendstoGtDist (hx:StepIci U x z) (hy:StepIci U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg] using
    (((hx.tendstoGtLim hx).add (hy.tendstoGtLim hy)).sub ((hx.tendstoGtLim hy).const_mul 2)).sqrt
/-- 由sq_abs推得tendstoGtLim2 -/
theorem tendstoGtLim2 (hx:StepIci U x z):Tendsto (fun i => (x i).mom1) 𝒰 (𝓝 z.mom1) :=
  hx.tendstoGtInt3 continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]
/-- 由单调性得StepIci U y z -/
theorem congr (hx:StepIci U x z) (h: ∀ᶠ i in (𝒰:Filter I), x i = y i):StepIci U y z :=
  ⟨hx.lamGt.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.clsE (h.mono fun i hi => by rw [hi])⟩
/-- 化简得StepIci U x z -/
theorem zX6 (hx:FilterDist 𝒰 x) (h: ∀ a, clsStep U x a = z.step a):StepIci U x z :=
  ⟨hx, fun a => by simp only [iioStep, h, ← z.left]⟩
/-- 由单调性得StepIci U y z -/
theorem evalBd4 (hx:StepIci U x z) (h:Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)):StepIci U y z := by
  obtain ⟨w, hy⟩ := exIntMs U (x := y) <| FilterDist.rootFilter fun ε hε =>
    ⟨x, hx.lamGt, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendstoGtDist hy) h)]
/-- 构造StepIci所需见证 -/
theorem adjTop (U:CRL.UFProd 𝒰 L N) (S: ∀ i, L i):StepIci U (fun i => ofLatEl (S i)) (ofLatEl (U.cls S)) := by
  refine zX6 (FilterDist.lowLeRfl (R := 1) (.of_forall fun i => ⟨fun a ha => stepEqTop _ (by linarith),
    fun a ha => stepEqBot3 _ ha⟩)) fun a => ?_
  simp only [clsStep, stepEqBot2]
  split_ifs
  exacts [U.idealIncEqTop, rfl, U.clsEqBot]
/-- 构造StepIci所需见证 -/
theorem const (U:CRL.UFProd 𝒰 L N) (c:ℝ):StepIci U (fun _ => const c) (const c) := by
  refine zX6 (FilterDist.lowLeRfl (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => constEqTop2 (ha.trans (neg_abs_le c)),
      fun a ha => constEqBot3 ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [clsStep, constEqBot]
  split_ifs
  exacts [U.idealIncEqTop, U.clsEqBot]
/-- 化简传递StepIci条件 -/
theorem box (hx:StepIci U x z) (hy:StepIci U y w):StepIci U (fun i => (APF.RMA.box (x i) (y i))) (APF.RMA.box z w) := by
  obtain ⟨v, hvAux⟩ := exIntMs U (hx.lamGt.box hy.lamGt)
  have norm:radius v^2 = radius (APF.RMA.box z w)^2 := by
    refine tendsto_nhds_unique (hvAux.tendstoGtLam.pow 2) ?_
    simp only [powEqMat]
    exact ((hx.tendstoGtLam.pow 2).add (hy.tendstoGtLam.pow 2)).add ((hx.tendstoGtLim hy).const_mul 2)
  have prod:radius v^2 = cPair v z+cPair v w := by
    refine tendsto_nhds_unique (hvAux.tendstoGtLam.pow 2) ?_
    simp only [powEqMat4]
    exact (hvAux.tendstoGtLim hx).add (hvAux.tendstoGtLim hy)
  rwa [← wId ((sq_le_sq₀ (valNN _) (valNN _)).1 norm.le) (norm.symm.trans prod).le]
/-- 多项式估算传递StepIci条件 -/
theorem comp (hx:StepIci U x z) {φ:ℝ → ℝ} (h:PrimesPmin φ) (hc:Continuous φ) :
    StepIci U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hvAux⟩ := exIntMs U (hx.lamGt.comp h)
  obtain ⟨C, hC⟩ := h.rankLePow
  have lim := hx.tendstoGtIntg hvAux (f := fun p => (φ p.1-p.2)^2) (by fun_prop) (C := 4*C^2+2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂:(1 + |p.1|)^2 ≤ 2*(1+p.1^2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1+p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← distEqMes2 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]
/-- 化简传递StepIci条件 -/
theorem inlLeDist (hx:StepIci U x z) (A:ℝ≥0):StepIci U (fun i => (x i).truncate A) (z.truncate A) := by
  simpa only [stepLeMaxLeftEq A (maxGt4 A)] using hx.comp (maxGt4 A) (by fun_prop)
/-- 化简传递StepIci条件 -/
theorem smul (hx:StepIci U x z) {t:I → ℝ≥0} {τ:ℝ≥0} (ht:Tendsto t 𝒰 (𝓝 τ)) :
    StepIci U (fun i => t i • x i) (τ • z) := by
  have fixed:StepIci U (fun i => τ • x i) (τ • z) := by
    simpa only [maxMinEq τ (mulGt9 τ)] using hx.comp (mulGt9 τ) (by fun_prop)
  refine fixed.evalBd4 ?_
  simpa only [RMA.dist_smul_smul_eq_abs_sub, sub_self, abs_zero, zero_mul, radius] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ:ℝ)).abs.mul hx.tendstoGtLam
/-- 用iInf_congr推出StepIci -/
theorem isoOfDistEq {L':I → Type u} [∀ i, CRL (L' i)] {N':Type u} [CRL N'] (U':CRL.UFProd 𝒰 L' N')
    (f: ∀ i, L i →o L' i) (hvAux: ∀ i a, val (f i a) = val a) (ht: ∀ i, f i ⊤ = ⊤) (F:N →o N')
    (hV: ∀ a, val (F a) = val a) (hT:F ⊤ = ⊤) (hF: ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx:StepIci U x z):StepIci U' (fun i => mapRank (f i) (hvAux i) (ht i) (x i)) (mapRank F hV hT z) := by
  refine ⟨hx.lamGt.valToNNRealCoe (.of_forall fun i => stepIdEq _ _ _ _), fun a => ?_⟩
  have dir:Directed (· ≥ ·) fun b:Iio a => clsStep U x b :=
    Antitone.directed_ge fun _ _ h => antitoneClsStep U x h
  rw [stepE2, hx.step, iioStep, iioStep, iInf_subtype', iInf_subtype',
    CRL.directedSupEq F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _
/-- 验证子模系的StepIci -/
theorem keyMvP {L₀:Type*} [CRL L₀] (f: ∀ i, L₀ →o L i) (hvAux: ∀ i a, val (f i a) = val a)
    (ht: ∀ i, f i ⊤ = ⊤) (F:L₀ →o N) (hV: ∀ a, val (F a) = val a) (hT:F ⊤ = ⊤)
    (hF: ∀ a, F a = U.cls fun i => f i a) (z:L2F L₀) :
    StepIci U (fun i => L2F.mapRank (f i) (hvAux i) (ht i) z) (L2F.mapRank F hV hT z) :=
  zX6 (FilterDist.boxLim (.of_forall fun _ => stepIdEq _ _ _ _)) fun _ => (hF _).symm
end StepIci
end APF.AemeasurableFst
end
end

/- P.M33755 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open RMA
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
/-- 要求存在A控制距离 -/
def L2F.FilterDist (𝒰:Ultrafilter I) (x: ∀ i, L2F (L i)):Prop :=
  ∀ ε > 0, ∃ A:ℝ≥0, ∀ᶠ i in (𝒰:Filter I), dist (x i) ((x i).truncate A) ≤ ε
section
namespace CRL.UFProd
end CRL.UFProd
open APF.CRL
open APF.CRL.UFProd
variable (U:CRL.UFProd 𝒰 L N)
/-- 验证子模系的IsL2Fil -/
theorem CRL.UFProd.iioGt2 {x: ∀ i, L2F (L i)} (h:L2F.FilterDist 𝒰 x) :
    IsL2Fil fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := AemeasurableFst.intMs U h
open Classical in
/-- 底元秩为零的完备秩格。 -/
def CRL.UFProd.mvPIffHyperfilter (x: ∀ i, L2F (L i)):L2F N :=
  if h:L2F.FilterDist 𝒰 x then L2F.ofIsFil (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.iioGt2 h) else 0
variable {x y: ∀ i, L2F (L i)}
/-- 把阶梯值化为下确界 -/
theorem CRL.UFProd.stepEqIio (h:L2F.FilterDist 𝒰 x) (a:ℝ):(U.mvPIffHyperfilter x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [mvPIffHyperfilter, dite_eq_left h]
/-- 核验子模系中的StepIci -/
private theorem CRL.UFProd.lamGtIsomorphic (h:L2F.FilterDist 𝒰 x):AemeasurableFst.StepIci U x (U.mvPIffHyperfilter x) := ⟨h, U.stepEqIio h⟩
/-- 构造L2F.FilterDist所需见证 -/
private theorem CRL.UFProd.limsupReal {z:L2F N} (h:AemeasurableFst.StepIci U x z):L2F.FilterDist 𝒰 x ∧ U.mvPIffHyperfilter x = z := ⟨h.lamGt, (U.lamGtIsomorphic h.lamGt).isomorphicA h⟩
/-- 由单调性证明limsupMonoEq -/
theorem CRL.UFProd.limsupMonoEq (h: ∀ᶠ i in (𝒰:Filter I), x i = y i):U.mvPIffHyperfilter x = U.mvPIffHyperfilter y := by
  by_cases hx:L2F.FilterDist 𝒰 x
  · exact (U.limsupReal ((U.lamGtIsomorphic hx).congr h)).2.symm
  · have hy: ¬ L2F.FilterDist 𝒰 y := fun hy => hx (AemeasurableFst.FilterDist.congr hy (h.mono fun _ e => e.symm))
    rw [mvPIffHyperfilter, mvPIffHyperfilter, dite_eq_right hx, dite_eq_right hy]
/-- 验证tendstoGtLim -/
theorem CRL.UFProd.tendstoGtLim (hx:L2F.FilterDist 𝒰 x) (hy:L2F.FilterDist 𝒰 y) :
    Tendsto (fun i => cPair (x i) (y i)) 𝒰 (𝓝 (cPair (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter y))) := (U.lamGtIsomorphic hx).tendstoGtLim (U.lamGtIsomorphic hy)
/-- 验证tendstoGtDist -/
theorem CRL.UFProd.tendstoGtDist (hx:L2F.FilterDist 𝒰 x) (hy:L2F.FilterDist 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter y))) := (U.lamGtIsomorphic hx).tendstoGtDist (U.lamGtIsomorphic hy)
/-- 验证tendstoGtLam -/
theorem CRL.UFProd.tendstoGtLam (hx:L2F.FilterDist 𝒰 x):Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.mvPIffHyperfilter x))) :=
  (U.lamGtIsomorphic hx).tendstoGtLam
/-- 验证tendstoGtLim2 -/
theorem CRL.UFProd.tendstoGtLim2 (hx:L2F.FilterDist 𝒰 x):Tendsto (fun i => (x i).mom1) 𝒰 (𝓝 (U.mvPIffHyperfilter x).mom1) :=
  (U.lamGtIsomorphic hx).tendstoGtLim2
/-- 推出L2F.FilterDist 𝒰 x -/
theorem L2F.FilterDist.rootFilter (h: ∀ ε > 0, ∃ y, L2F.FilterDist 𝒰 y ∧ ∀ᶠ i in (𝒰:Filter I), dist (x i) (y i) ≤ ε) :
    L2F.FilterDist 𝒰 x := AemeasurableFst.FilterDist.rootFilter h
/-- 推出L2F.FilterDist 𝒰 x' -/
theorem L2F.FilterDist.valToNNRealCoe {L':I → Type u} [∀ i, CRL (L' i)] {x': ∀ i, L2F (L' i)} (hx:L2F.FilterDist 𝒰 x)
    (h: ∀ᶠ i in (𝒰:Filter I), (x' i).rankMes = (x i).rankMes):L2F.FilterDist 𝒰 x' := AemeasurableFst.FilterDist.valToNNRealCoe hx h
/-- 推出L2F.FilterDist 𝒰 x -/
theorem L2F.FilterDist.boxLim {μ:Measure ℝ} (h: ∀ᶠ i in (𝒰:Filter I), (x i).rankMes = μ) :
    L2F.FilterDist 𝒰 x := AemeasurableFst.FilterDist.boxLim h
/-- 验证i满足L2F.FilterDist -/
theorem CRL.UFProd.limE (hx:L2F.FilterDist 𝒰 x) (hy:L2F.FilterDist 𝒰 y) :
    L2F.FilterDist 𝒰 (fun i => (APF.RMA.box (x i) (y i))) ∧ U.mvPIffHyperfilter (fun i => (APF.RMA.box (x i) (y i))) = (APF.RMA.box (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter y)) :=
  U.limsupReal ((U.lamGtIsomorphic hx).box (U.lamGtIsomorphic hy))
/-- L2F.FilterDist对数乘的封闭性 -/
theorem CRL.UFProd.limE2 (hx:L2F.FilterDist 𝒰 x) {t:I → ℝ≥0} {τ:ℝ≥0} (ht:Tendsto t 𝒰 (𝓝 τ)) :
    L2F.FilterDist 𝒰 (fun i => t i • x i) ∧ U.mvPIffHyperfilter (fun i => t i • x i) = τ • U.mvPIffHyperfilter x := U.limsupReal ((U.lamGtIsomorphic hx).smul ht)
/-- 验证子模系的L2F.FilterDist -/
theorem CRL.UFProd.cls3 (S: ∀ i, L i) :
    L2F.FilterDist 𝒰 (fun i => L2F.ofLatEl (S i)) ∧ U.mvPIffHyperfilter (fun i => L2F.ofLatEl (S i)) = L2F.ofLatEl (U.cls S) :=
  U.limsupReal (.adjTop U S)
/-- 验证子模系的L2F.FilterDist -/
theorem CRL.UFProd.const4 (c:ℝ):L2F.FilterDist 𝒰 (fun i => (L2F.const c:L2F (L i))) ∧
    U.mvPIffHyperfilter (fun _ => L2F.const c) = L2F.const c := U.limsupReal (.const U c)
/-- 核验子模系中的truncate -/
theorem CRL.UFProd.lim7 (hx:L2F.FilterDist 𝒰 x) (A:ℝ≥0):U.mvPIffHyperfilter (fun i => (x i).truncate A) = (U.mvPIffHyperfilter x).truncate A :=
  (U.limsupReal ((U.lamGtIsomorphic hx).inlLeDist A)).2
/-- 核验子模系中的mapRank -/
theorem CRL.UFProd.clsGt {L':I → Type u} [∀ i, CRL (L' i)] {N':Type u} [CRL N'] (U':CRL.UFProd 𝒰 L' N')
    (f: ∀ i, L i →o L' i) (hvAux: ∀ i a, val (f i a) = val a) (ht: ∀ i, f i ⊤ = ⊤) (F:N →o N')
    (hV: ∀ a, val (F a) = val a) (hT:F ⊤ = ⊤) (hF: ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx:L2F.FilterDist 𝒰 x):L2F.mapRank F hV hT (U.mvPIffHyperfilter x) = U'.mvPIffHyperfilter fun i => L2F.mapRank (f i) (hvAux i) (ht i) (x i) :=
  (U'.limsupReal ((U.lamGtIsomorphic hx).isoOfDistEq U' f hvAux ht F hV hT hF)).2.symm
/-- 验证limFilterGt -/
theorem CRL.UFProd.limFilterGt {L₀:Type*} [CRL L₀] (f: ∀ i, L₀ →o L i) (hvAux: ∀ i a, val (f i a) = val a)
    (ht: ∀ i, f i ⊤ = ⊤) (F:L₀ →o N) (hV: ∀ a, val (F a) = val a) (hT:F ⊤ = ⊤)
    (hF: ∀ a, F a = U.cls fun i => f i a) (z:L2F L₀) :
    L2F.mapRank F hV hT z = U.mvPIffHyperfilter fun i => L2F.mapRank (f i) (hvAux i) (ht i) z :=
  (U.limsupReal (.keyMvP f hvAux ht F hV hT hF z)).2.symm
/-- 选取lim满足lim -/
theorem CRL.UFProd.filterEqLim (C:ℝ) (_h: ∀ i, totalRank (L i) ≤ C): ∃ lim:(∀ i, L2F (L i)) → L2F N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰:Filter I), dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε) →
      cPair (lim x) (lim y) = ultralimit 𝒰 (fun i => cPair (x i) (y i)) ∧ lim (fun i => (APF.RMA.box (x i) (y i))) = (APF.RMA.box (lim x) (lim y)) ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.mvPIffHyperfilter, fun x y h => ?_⟩
  have hx:L2F.FilterDist 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy:L2F.FilterDist 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(subEqZeroAbsNonposIffGt (U.tendstoGtLim hx hy)).symm, (U.limE hx hy).2, U.stepEqIio hx⟩
end
end APF
end
end

/- P.M04798 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace APF.ComplUnion
universe u
open SMS SMS.Sub FMS RMA
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 将L2F.rankMeas化为数乘 -/
theorem card119 (x y:M.F):L2F.rankMeas (sub49 ι x) (sub49 ι y) = (Fintype.card ι:ℝ≥0) • L2F.rankMeas x y :=
  L2F.mesE _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, L2F.jointIci, stepE9, stepE9, ← subSmEq, subCardEq, subCardEq, subEqCard2,
      NNReal.coe_natCast]
/-- 把rankMes化为数乘 -/
theorem card83 (x:M.F):(sub49 ι x).rankMes = (Fintype.card ι:ℝ≥0) • x.rankMes := by
  rw [L2F.rankMes, card119, Measure.map_smul _ (by fun_prop), L2F.rankMes]
/-- 用外延性证sub49与box换序 -/
theorem lawCardEq (x y:M.F):sub49 ι (APF.RMA.box x y) = (APF.RMA.box (sub49 ι x) (sub49 ι y)) := by
  have law:(sub49 ι (APF.RMA.box x y)).rankMes = (APF.RMA.box (sub49 ι x) (sub49 ι y)).rankMes := by
    rw [card83, L2F.mes9, L2F.mes9, card119, Measure.map_smul _ (by fun_prop)]
  apply APF.L2F.ext
  funext c
  refine (RLat.aEqB3 ?_ (by rw [← L2F.rankstep, ← L2F.rankstep, law])).symm
  refine L2F.stepBd5 (fun a b => ?_) c
  rw [stepE9, stepE9, stepE9, ← subSmEq]
  exact spanBd2 (L2F.stepBd3 x y a b)
/-- 逐点证sub49为零 -/
theorem valEqZero665:sub49 ι (0:M.F) = 0 := by
  apply APF.L2F.ext
  funext a
  rw [stepE9, L2F.stepEqBot, L2F.stepEqBot]
  split_ifs
  exacts [subEqTop3, subEqBot8]
/-- 改写传递L2F.IsOpp条件 -/
theorem atomA {x x':M.F} (h:L2F.IsOpp x x'):L2F.IsOpp (sub49 ι x) (sub49 ι x') := by
  rw [L2F.IsOpp, ← lawCardEq, h, valEqZero665]
/-- 逐点得sub49 Unit x=x -/
theorem xE28 (x:M.F):sub49 Unit x = x := L2F.ext (funext fun a => nId (x.step a))
/-- 选取E满足等价条件 -/
theorem subIff33 {x x':M.F} (h:L2F.IsOpp x x'): ∃ E:Set M.toSMS.saEnd,
    ∀ (ι:Type) [Fintype ι] (S:M.Sub ι), L2F.PairingsAt (sub49 ι x) (sub49 ι x') S ↔ ∀ e ∈ E, S.sub3 e ≤ S := by
  choose e he h₁ h₂ using fun a (ha:x.rankMes {a} = 0) => mulEqSub (h.isComplMap ha)
  have cut: ∀ (ι:Type) [Fintype ι] (S:M.Sub ι) a ha,
      S.sub3 (e a ha) ≤ S ↔ S = S ⊓ (sub49 ι x).step a ⊔ S ⊓ (sub49 ι x').step (-a) := fun ι _ S a ha => by
    rw [subIff10 (he a ha), sub68, sub68 (1-e a ha), h₁, h₂, stepE9, stepE9]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((atomA h).sEqStep2 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [card83, smul_apply, ha, smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [card83, smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)
/-- 改写证映射保持L2F.PairingsAt -/
theorem subIffSub {x x':M.F} (h:L2F.IsOpp x x') (t:Matrix κ ι R) {S:M.Sub ι}
    (hS:L2F.PairingsAt (sub49 ι x) (sub49 ι x') S):L2F.PairingsAt (sub49 κ x) (sub49 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := subIff33 h
  refine (hE κ _).2 fun e he => ?_
  rw [subtySubmEq]
  exact Sub.monoE t ((hE ι S).1 hS e he)
/-- 取逆像保持L2F.PairingsAt -/
theorem comapSubm13 {x x':M.F} (h:L2F.IsOpp x x') (t:Matrix κ ι R) {S:M.Sub κ}
    (hS:L2F.PairingsAt (sub49 κ x) (sub49 κ x') S):L2F.PairingsAt (sub49 ι x) (sub49 ι x') (S.comap t) := by
  obtain ⟨E, hE⟩ := subIff33 h
  refine (hE ι _).2 fun e he => ?_
  rw [← comapSmIff, ← subtySubmEq]
  exact (monotoneLLe e (comapLeB t S)).trans ((hE κ S).1 hS e he)
/-- 用h𝒰推出L2F.PairingsAt -/
theorem genXE {x x':M.F} (h:L2F.IsOpp x x') {𝒰:Set (M.Sub Unit)} (h𝒰: ∀ U ∈ 𝒰, L2F.PairingsAt x x' U)
    {S:M.Sub ι} (hS:GeneratedBy 𝒰 ι S):L2F.PairingsAt (sub49 ι x) (sub49 ι x') S := by
  induction hS with
  | gen hU => rw [xE28, xE28]; exact h𝒰 _ hU
  | bot => exact (atomA h).supInc.1
  | inf _ _ a b => exact (atomA h).supInc.2.2.2.1 a b
  | sup _ _ a b => exact (atomA h).supInc.2.2.1 a b
  | map t _ a => exact subIffSub h t a
  | comap t _ a => exact comapSubm13 h t a
end APF.ComplUnion
end
end

/- P.M31527 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L:Type*} [CRL L] {P:Sublattice L} {d:L → ℝ}
/-- 改写得cPair (ofLatEl⊥) x=0 -/
theorem matEqZero16 (x:L2F L):cPair (ofLatEl ⊥) x = 0 := by rw [botEqZero, matEqZero2]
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
variable {L:Type*} [CRL L]
open RMA
/-- 定义DegMat -/
def DegMat (deg:L → EReal) (h:L2F L):Prop :=
  (∀ S, deg S ≤ (cPair (ofLatEl S) h:ℝ)) ∧ ∀ a, deg (h.step a) = (cPair (ofLatEl (h.step a)) h:ℝ)
/-- 要求DegBot含bot及top -/
structure DegBot (deg:L → EReal):Prop where
  bot:deg ⊥ = 0
  top:deg ⊤ ≠ ⊥
  ne_top: ∀ a, deg a ≠ ⊤
  sup: ∀ a b, deg a+deg b ≤ deg (a ⊔ b)+deg (a ⊓ b)
  existsIdealWellFoundedGt: @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg
/-- 用积分定义polyMvP2 -/
def polyMvP2 (deg:L → EReal) (h x:L2F L):ℝ≥0∞ :=
  ∫⁻ a, (((cPair (ofLatEl (x.step a)) h:ℝ):EReal)-deg (x.step a)).toENNReal
variable {deg totalDegreeLeMul:L → EReal} {h h':L2F L}
/-- 将deg的顶元值化为mom1 -/
theorem DegMat.addEqRange (H:DegMat deg h)
    (existsIdealWellFoundedGt: @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.mom1:ℝ) := by
  let _ := RLat.metSpace (L := L)
  refine le_antisymm (top3 h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1:Tendsto (fun n:ℕ => RLat.rkDist (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [RLat.subE3 le_top, totalRank, sub_self] using (tendstoGtStep4 h).const_sub (totalRank L)
  have lim:Tendsto (fun n:ℕ => cPair (ofLatEl (h.step (-n))) h) atTop (𝓝 h.mom1) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => top3 h ▸ matTop (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (radius h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (existsIdealWellFoundedGt ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
/-- 用EReal刻画toENNReal -/
private theorem eRealIff {e:ℝ} {g:EReal} {r:ℝ} (hr:0 ≤ r) :
    ((e:EReal)-g).toENNReal ≤ ENNReal.ofReal r ↔ ((e-r:ℝ):EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
/-- 由matEqZero16推得matGt61 -/
private theorem DegMat.matGt61 (hd:DegBot deg) (H:DegMat deg h) :
    ValBotLiminfLe.BotTopLiminf fun S => (((cPair (ofLatEl S) h:ℝ):EReal)-deg S).toENNReal := by
  refine ⟨by simp [ValBotLiminfLe.matEqZero16, hd.bot], by simp [H.addEqRange hd.existsIdealWellFoundedGt, top3], ?_⟩
  let _ := RLat.metSpace (L := L)
  have cont:Continuous fun S:L => cPair (ofLatEl S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => matTop S T h) ?_)
    have lim:Tendsto (fun S => RLat.rkDist S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (radius h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.existsIdealWellFoundedGt).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r:ℝ)))))) using 1
    ext S
    simpa using eRealIff r.coe_nonneg
/-- 核验子模系中的polyMvP2 -/
theorem DegMat.lowerDeg (hd:DegBot deg) (H:DegMat deg h):LowerSemicontinuous (polyMvP2 deg h) :=
  (H.matGt61 hd).lowerSemicontAux2
/-- 选取y满足有界条件 -/
theorem DegMat.rangeLtDeg (hd:DegBot deg) (H:DegMat deg h) (x:L2F L) {ε:ℝ} (hε:0 < ε) :
    ∃ y:L2F L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ polyMvP2 deg h y ≤ polyMvP2 deg h x := (H.matGt61 hd).exIsEval x hε
end L2F
end APF
end
end

/- P.M94229 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MsCompl
section Level
variable {X:Type*} [MeasurableSpace X] {P:Measure X} [IsFiniteMeasure P] {A:ℝ → Set X}
  {ρ:Measure ℝ} [IsFiniteMeasure ρ]
open Classical in
/-- 用上确界定义top -/
private def top (A:ℝ → Set X) (p:X):EReal := ⨆ q:ℚ, if p ∈ A q then ((q:ℝ):EReal) else ⊥
/-- 商与分次中top A可测 -/
private theorem msTop (hA: ∀ a, MeasurableSet (A a)):Measurable (top A) :=
  Measurable.iSup fun q => Measurable.ite (hA q) measurable_const measurable_const
omit [MeasurableSpace X] in
/-- 用top A p控制(q:ℝ):EReal -/
private theorem eLeTop {p:X} {q:ℚ} (h:p ∈ A q):((q:ℝ):EReal) ≤ top A p :=
  le_iSup_of_le q (ite_eq_left h).ge
omit [MeasurableSpace X] in
/-- 选取q使a<q∧p∈A q -/
private theorem aStrictBd3 {p:X} {a:ℝ} (h:(a:EReal) < top A p): ∃ q:ℚ, a < q ∧ p ∈ A q := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  split_ifs at hq with hp
  exacts [⟨q, EReal.coe_lt_coe_iff.1 hq, hp⟩, absurd hq not_lt_bot]
/-- 化简证双向比较得top A p≠⊥ -/
private theorem topNeBot2 (hA: ∀ a, MeasurableSet (A a)) (hρ: ∀ a, P.real (A a) = ρ.real (Ici a))
    (hu:P.real univ = ρ.real univ): ∀ᵐ p ∂P, top A p ≠ ⊥ := by
  have null:P.real {p | top A p = ⊥} ≤ 0 := by
    have lim := (tendstoGtReal3 (ρ := ρ)).const_sub (ρ.real univ)
    rw [sub_self] at lim
    refine ge_of_tendsto' lim fun n => ?_
    rw [← hρ, ← hu, ← measureReal_compl (hA _)]
    refine measureReal_mono fun p hp hn => ?_
    have := eLeTop (A := A) (q := -n) (by simpa using hn)
    rw [show top A p = ⊥ from hp] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)
omit [IsFiniteMeasure P] in
/-- 商与分次中有p∈A a -/
private theorem pMem17 (anti: ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (a:ℝ) :
    ∀ᵐ p ∂P, (a:EReal) < top A p → p ∈ A a := by
  have all: ∀ᵐ p ∂P, ∀ q:ℚ, a < q → p ∈ A q → p ∈ A a :=
    ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti a q h.le
  filter_upwards [all] with p hp h
  obtain ⟨q, hq, mem⟩ := aStrictBd3 h
  exact hp q hq mem
/-- 化简证双向比较得top A p≠⊤ -/
private theorem topNe4 (anti: ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (hρ: ∀ a, P.real (A a) = ρ.real (Ici a)) :
    ∀ᵐ p ∂P, top A p ≠ ⊤ := by
  have null:P.real {p | top A p = ⊤} ≤ 0 := by
    refine ge_of_tendsto' (tendstoGtReal2 (ρ := ρ)) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [pMem17 anti n] with p hp h
    exact hp (lt_of_lt_of_eq (EReal.coe_lt_top _) (Eq.symm h))
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)
/-- 选取函数T满足Measurable -/
theorem smEqDep (hA: ∀ a, MeasurableSet (A a)) (anti: ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ: ∀ a, P.real (A a) = ρ.real (Ici a)) (hu:P.real univ = ρ.real univ) :
    ∃ T:X → ℝ, Measurable T ∧ ∀ a, {p | a ≤ T p} =ᵐ[P] A a := by
  have measGt:Measurable fun p => (top A p).toReal := (msTop hA).ereal_toReal
  have real: ∀ᵐ p ∂P, ((top A p).toReal:EReal) = top A p := by
    filter_upwards [topNeBot2 hA hρ hu, topNe4 anti hρ] with p hb ht using EReal.coe_toReal ht hb
  refine ⟨_, measGt, fun a => (ae_eq_of_ae_subset_of_measure_ge ?_ ?_ (hA a).nullMeasurableSet
    (measure_ne_top _ _)).symm⟩
  · have all: ∀ᵐ p ∂P, ∀ q:ℚ, q < a → p ∈ A a → p ∈ A q :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti q a h.le
    filter_upwards [all, real] with p hp e mem
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb
    exact h₁.le.trans (EReal.coe_le_coe_iff.1 ((eLeTop (hp q h₂ mem)).trans e.ge))
  · refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    change P.real _ ≤ P.real _
    rw [hρ]
    refine ge_of_tendsto' (tendstoGtReal a) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [pMem17 anti (a-1/(n+1)), real] with p hp e h
    refine hp (lt_of_lt_of_eq (EReal.coe_lt_coe_iff.2 ?_) e)
    exact (sub_lt_self a Nat.one_div_pos_of_nat).trans_le h
end Level
variable {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν]
/-- 用条件集定义comapMap -/
private def comapMap (m ν:Measure Ω):Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv ν p.1}
omit [IsFiniteMeasure ν] in
/-- 推出MeasurableSet (comapMap m ν) -/
private theorem msSet12 (m:Measure Ω):MeasurableSet (comapMap m ν) :=
  measurableSet_lt (by fun_prop) (by fun_prop)
/-- 用外延性，将restrict值化为r -/
private theorem volumeEqR {r:ℝ≥0∞} (hr:r ≤ 1) :
    volume.restrict (Ioo (0:ℝ) 1) {u | ENNReal.ofReal u < r} = r := by
  lift r to ℝ≥0 using (hr.trans_lt ENNReal.one_lt_top).ne
  have e:{u | ENNReal.ofReal u < r} ∩ Ioo (0:ℝ) 1 = Ioo 0 (r:ℝ) := by
    ext u
    have hr':(r:ℝ) ≤ 1 := by exact_mod_cast hr
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, (ENNReal.ofReal_lt_coe_iff h.2.1.le).1 h.1⟩
    · exact fun h => ⟨(ENNReal.ofReal_lt_coe_iff h.1.le).2 h.2, h.1, h.2.trans_le hr'⟩
  rw [Measure.restrict_apply' measurableSet_Ioo, e]
  simp
/-- 用外延性，将prod值化为m E -/
private theorem prod54 {m:Measure Ω} (h:m ≤ ν) {E:Set Ω} (hE:MeasurableSet E) :
    ν.prod (volume.restrict (Ioo (0:ℝ) 1)) (Prod.fst ⁻¹' E ∩ comapMap m ν) = m E := by
  have := isFiniteMeasure_of_le ν h
  rw [Measure.prod_apply ((measurable_fst hE).inter (msSet12 m)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h), ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with ω hω
  by_cases hE:ω ∈ E
  · rw [indicator_of_mem hE, ← volumeEqR hω]
    congr 1
    ext u
    simp [comapMap, hE]
  · rw [indicator_of_notMem hE, preimage_inter]
    exact measure_mono_null (t := ∅) (fun u hu => hE hu.1) measure_empty
/-- 化简证使映射与ν相等 -/
theorem ici4 {m:ℝ → Measure Ω} (hle: ∀ a, m a ≤ ν) (anti:Antitone m) {ρ:Measure ℝ}
    [IsFiniteMeasure ρ] (hρ: ∀ a, (m a).real univ = ρ.real (Ici a)) (hu:ν.real univ = ρ.real univ) :
    ∃ μ:Measure (Ω × ℝ), μ.map Prod.fst = ν ∧ ∀ E a, MeasurableSet E → μ (E ×ˢ Ici a) = m a E := by
  have:IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  have := fun a => isFiniteMeasure_of_le ν (hle a)
  set P := ν.prod (volume.restrict (Ioo (0:ℝ) 1))
  have fst:P.map Prod.fst = ν := by simp [P]
  have mono: ∀ a b, a ≤ b → comapMap (m b) ν ≤ᵐ[P] comapMap (m a) ν := fun a b h => by
    have le:(m b).rnDeriv ν ≤ᵐ[ν] (m a).rnDeriv ν :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle a)),
          Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle b))]
        exact anti h s
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp mem using lt_of_lt_of_le mem hp
  obtain ⟨T, hT, level⟩ := smEqDep (P := P) (fun a => msSet12 (m a)) mono
    (fun a => by rw [← hρ, Measure.real, Measure.real, ← prod54 (hle a) .univ]; simp [P])
    (by rw [← hu, ← fst, map_measureReal_apply measurable_fst .univ, preimage_univ])
  have pair:Measurable fun p:Ω × ℝ => (p.1, T p) := measurable_fst.prodMk hT
  refine ⟨P.map fun p => (p.1, T p), ?_, fun E a hE => ?_⟩
  · rw [Measure.map_map measurable_fst pair]
    exact fst
  · rw [Measure.map_apply pair (hE.prod measurableSet_Ici), ← prod54 (hle a) hE]
    exact measure_congr (ae_eq_set_inter (Filter.EventuallyEqSet.refl (ae P) (Prod.fst ⁻¹' E)) (level a))
omit [IsFiniteMeasure ν] in
/-- 用ν E控制μ -/
theorem addBd149 {μ:Measure (Ω × ℝ)} {g:Ω → ℝ} (hg:Measurable g) {b δ:ℝ} (hδ:0 < δ)
    (h: ∀ s E, MeasurableSet E → (∀ ω ∈ E, s ≤ g ω) → μ (E ×ˢ Ici (b-s)) ≤ ν E) {E:Set Ω}
    (hE:MeasurableSet E):μ {p | p.1 ∈ E ∧ b+δ ≤ p.2+g p.1} ≤ ν E := by
  let slice:ℤ → Set Ω := fun k => E ∩ (fun ω => ⌊g ω/δ⌋) ⁻¹' {k}
  have measGt: ∀ k, MeasurableSet (slice k) := fun k =>
    hE.inter ((hg.div_const δ).floor (measurableSet_singleton k))
  have disjointSpan:Pairwise (Function.onFun Disjoint slice) := fun k l existsDenCast =>
    disjoint_left.2 fun ω hk hl => existsDenCast (hk.2.symm.trans hl.2)
  have cover: ⋃ k, slice k = E :=
    Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun ω hω => mem_iUnion.2 ⟨_, hω, rfl⟩
  calc μ {p | p.1 ∈ E ∧ b+δ ≤ p.2+g p.1} ≤ μ (⋃ k:ℤ, slice k ×ˢ Ici (b-k*δ)) := by
        refine measure_mono fun p hp => mem_iUnion.2 ⟨⌊g p.1/δ⌋, ⟨hp.1, rfl⟩, ?_⟩
        have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (g p.1/δ))
        simp only [mem_Ici]
        linarith [hp.2]
    _ ≤ ∑' k, ν (slice k) := by
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => h _ _ (measGt k) fun ω hω => ?_)
        rw [← show ⌊g ω/δ⌋ = k from hω.2]
        exact (le_div_iff₀ hδ).1 (Int.floor_le _)
    _ = ν E := by rw [← measure_iUnion disjointSpan measGt, cover]
end APF.MsCompl
end
end

/- P.M25147 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- MsSpaceCell含ν及fin -/
structure MsSpaceCell (Ω:Type*) [MeasurableSpace Ω] (L:Type*) [CRL L] where
  ν:Measure Ω
  fin:IsFiniteMeasure ν
  cell:Set Ω → L
  hCellEqTop:cell Set.univ = ⊤
  hCellE: ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  hCell2: ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  hCellEqReal: ∀ E, MeasurableSet E → val (cell E) = ν.real E
/-- 实现projectionType14实例 -/
instance gi1514x24x0:projectionType14 @MsSpaceCell.fin := @MsSpaceCell.fin
namespace MsSpaceCell
variable {Ω:Type*} [MeasurableSpace Ω] {L:Type*} [CRL L] (C:MsSpaceCell Ω L)
open RMA L2F
/-- 化简得C.cell ∅=⊥ -/
theorem cellEqBot:C.cell ∅ = ⊥ := CRL.aEqBot (by rw [C.hCellEqReal _ .empty]; simp)
/-- 改写得C.cell E≤C.cell F -/
theorem cellBd {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine RLat.aLeB (sub_nonpos.2 ?_)
  rw [← C.hCellE E F hE hF, C.hCellEqReal E hE, C.hCellEqReal _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
/-- 比较cell在E和F处 -/
private theorem cellBd3 {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:E ⊆ F) :
    C.cell E ≤ C.cell F := C.cellBd hE hF h.eventuallySubset
/-- 双向比较得C.cell E=C.cell F -/
private theorem cell15 {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cellBd hE hF h.subset).antisymm (C.cellBd hF hE h.symm.subset)
/-- 推出totalRank L=C.ν.real Set.univ -/
private theorem matEqRange:totalRank L = C.ν.real Set.univ := by rw [totalRank, ← C.hCellEqTop, C.hCellEqReal _ .univ]
/-- 由disjoint_iff推得disjointCell -/
private theorem disjointCell {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.hCellE E F hE hF, h.inter_eq, C.cellEqBot]
/-- 构造IsCompl所需见证 -/
theorem isComplCell {E:Set Ω} (hE:MeasurableSet E):IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjointCell hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.hCell2 _ _ hE hE.compl, Set.union_compl_self, C.hCellEqTop]⟩
/-- 归纳，把C.cell化为上确界 -/
theorem cell2 {E:ℕ → Set Ω} (hE: ∀ n, MeasurableSet (E n)):C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have measGt: ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite: ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.hCell2 _ _ (measGt n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (RLat.aEqB3 (iSup_le fun n => C.cellBd3 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.hCellEqReal _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.hCellEqReal _ (measGt n)).ge.trans (RLat.strictMonotoneLe (finite n))
/-- 归纳，把C.cell化为下确界 -/
theorem cellE {E:ℕ → Set Ω} (hE: ∀ n, MeasurableSet (E n)):C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have measGt: ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite: ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.hCellE _ _ (measGt n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine RLat.aEqB3 (le_iInf fun n => C.cellBd3 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.hCellEqReal _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measGt n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (RLat.strictMonotoneLe (finite n)).trans (C.hCellEqReal _ (measGt n)).le
/-- 用hCellEqReal推出IsL2Fil -/
private theorem cellGt2 {g:Ω → ℝ} (hg:Measurable g) (h:MemLp g 2 C.ν) :
    IsL2Fil fun a => C.cell {ω | a ≤ g ω} := by
  refine MsCompl.antitoneAnti (fun a b hab => C.cellBd3 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.hCellEqReal _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.matEqRange
/-- 验证素幂滤过的IsL2Fil -/
theorem cellGt (f:Lp ℝ 2 C.ν) :
    IsL2Fil fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.cellGt2 (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
/-- 由L2F.ofIsFil构造subMemL -/
def subMemL (f:Lp ℝ 2 C.ν):L2F L := L2F.ofIsFil (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.cellGt f)
/-- 把阶梯值化为C.cell -/
theorem subMemEqCell (f:Lp ℝ 2 C.ν) {g:Ω → ℝ} (hg:Measurable g) (h:f =ᵐ[C.ν] g) (a:ℝ) :
    (C.subMemL f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell15 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact iff_of_eq (congrArg (a ≤ ·) (h₂.symm.trans h₁))
/-- 验证条件集满足MeasurableSet -/
private theorem exLogCard {g:Ω → ℝ} (hg:Measurable g) (a:ℝ):MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
/-- 选取函数g满足Measurable -/
private theorem idealBd2 (f:Lp ℝ 2 C.ν): ∃ g:Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
/-- 验证素幂滤过的AEMeasurable -/
private theorem aEGtVolume (f g:Lp ℝ 2 C.ν):AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
/-- 按定义，把rankMeas化为映射 -/
theorem subMem14 (f g:Lp ℝ 2 C.ν):rankMeas (C.subMemL f) (C.subMemL g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, efA⟩ := C.idealBd2 f
  obtain ⟨g', hg, eg⟩ := C.idealBd2 g
  rw [Measure.map_congr (efA.prodMk eg)]
  refine mesE _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.subMemEqCell f hf efA,
    C.subMemEqCell g hg eg, ← C.hCellE _ _ (exLogCard hf a) (exLogCard hg b), C.hCellEqReal _ ((exLogCard hf a).inter (exLogCard hg b))]
  rfl
/-- 把rankMes化为C.ν.map f -/
theorem subMem6 (f:Lp ℝ 2 C.ν):(C.subMemL f).rankMes = C.ν.map f := by
  rw [rankMes, subMem14, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aEGtVolume f f)]
  rfl
/-- 改写得Isometry C.subMemL -/
theorem isoSubMem:Isometry C.subMemL := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [distsub, subMem14, integral_map (C.aEGtVolume f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
/-- 逐点得C.subMemL 0=0 -/
theorem subEqZero:C.subMemL 0 = 0 := by
  apply APF.L2F.ext; funext a
  rw [C.subMemEqCell 0 measurable_zero (Lp.coeFn_zero ..), stepEqBot]
  split_ifs with h <;> simp [h, C.hCellEqTop, C.cellEqBot]
/-- 验证数乘满足C.subMemL -/
private theorem subMem25 (f g:Lp ℝ 2 C.ν):C.subMemL (f+g) = (APF.RMA.box (C.subMemL f) (C.subMemL g)) ∧
    cPair (C.subMemL f) (C.subMemL g) = inner ℝ f g ∧ ∀ a:ℝ≥0, C.subMemL ((a:ℝ) • f) = a • C.subMemL f :=
  addEqMat2 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isoSubMem.dist_eq v w) C.subEqZero trivial trivial
/-- 把C.subMemL化为APF.RMA.box -/
theorem subMemE (f g:Lp ℝ 2 C.ν):C.subMemL (f+g) = (APF.RMA.box (C.subMemL f) (C.subMemL g)) := (C.subMem25 f g).1
/-- 证明subMemL与数乘相容 -/
theorem subMemE2 (c:ℝ≥0) (f:Lp ℝ 2 C.ν):C.subMemL ((c:ℝ) • f) = c • C.subMemL f := (C.subMem25 f f).2.2 c
/-- 将cPair值化为inner ℝ f g -/
theorem matEqInner (f g:Lp ℝ 2 C.ν):cPair (C.subMemL f) (C.subMemL g) = inner ℝ f g := (C.subMem25 f g).2.1
/-- 改写验证IsOpp -/
theorem subMem10 (f:Lp ℝ 2 C.ν):IsOpp (C.subMemL f) (C.subMemL (-f)) := by
  rw [IsOpp, ← subMemE, add_neg_cancel, subEqZero]
/-- 改写验证stepCan -/
theorem subMem11 (f g:Lp ℝ 2 C.ν):stepCan (C.subMemL f) (C.subMemL (-f)) (C.subMemL g) :=
  ((C.subMem10 f).sEqStep _).2 (by rw [matEqInner, matEqInner, inner_neg_right, add_neg_cancel])
/-- 将S化为补集 -/
def MsSetCell (S:L):Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
/-- 改写得C.MsSetCell (C.cell E) -/
theorem cellA2 {E:Set Ω} (hE:MeasurableSet E):C.MsSetCell (C.cell E) := fun F hF => by
  rw [← C.hCellE E F hE hF, ← C.hCellE E _ hE hF.compl, ← C.hCell2 _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
/-- 用和刻画补集 -/
private theorem cellIff3 (S:L) {E:Set Ω} (hE:MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E)+val (S ⊓ C.cell Eᶜ) :=
  MsCompl.cellIff3 (C.isComplCell hE).disjoint S
/-- 改写证证val对交次可加 -/
private theorem cellBd6 {S:L} {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F))+val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.hCellE E F hE hF, C.hCellE E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.cellIff3 _ hF]
  exact MsCompl.cellIffBdEq (C.isComplCell hF).disjoint h (C.cellA2 hE F hF)
/-- 用val控制和 -/
private theorem cellBd5 (S:L) {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:Disjoint E F):val (S ⊓ C.cell E)+val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.hCell2 E F hE hF]
  exact MsCompl.addBd207 (C.disjointCell hE hF h) S
/-- 选取μ控制μ -/
private theorem realEqCell3 {S:L} (h:C.MsSetCell S): ∃ μ:Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le: ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (RLat.strictMonotoneLe inf_le_right).trans (C.hCellEqReal E hE).le
  obtain ⟨μ, _, hμ⟩ := real4 C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CRL.padicNonneg _) le
    fun E F hE hF disjointSpan => by
      refine le_antisymm ?_ (C.cellBd5 S hE hF disjointSpan)
      have := C.cellBd6 (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disjointSpan.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
/-- 将cPair展开为积分 -/
private theorem matEqInt8 {S:L} {μ:Measure Ω} (le:μ ≤ C.ν)
    (hμ: ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f:Lp ℝ 2 C.ν) :
    cPair (ofLatEl S) (C.subMemL f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.idealBd2 f
  have law:(rkBd ⊥ S (C.subMemL f)).rankMes = μ.map g := mesIciEq _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CRL.subE19, rkEqStep, CRL.val_bot, sub_zero, sup_bot_eq,
      C.subMemEqCell f hg e, inf_comm]
    exact hμ _ (exLogCard hg a)
  have mean := rkEqMat ⊥ S (C.subMemL f)
  rw [botEqZero, matEqZero2, sub_zero, L2F.mom1, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
/-- 用量化式刻画C.MsSetCell -/
theorem sEqStep2 (S:L):C.MsSetCell S ↔ ∀ f, L2F.PairingsAt (C.subMemL f) (C.subMemL (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.realEqCell3 h
    rw [L2F.PairingsAt, C.matEqInt8 le hμ, C.matEqInt8 le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f:Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have measGt:Measurable (E.indicator fun _ => (1:ℝ)) := measurable_const.indicator hE
    have efA:f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom:(C.subMemL f).rankMes {1/2} = 0 := by
      rw [subMem6, Measure.map_congr efA, Measure.map_apply measGt (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h:ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.subMem10 f).sEqStep2 S).1 (h f) _ atom
    rw [C.subMemEqCell f measGt efA, C.subMemEqCell (-f) measGt.neg ((Lp.coeFn_neg f).trans efA.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h:ω ∈ E <;> norm_num [h]
/-- C.MsSetCell对阶梯值的封闭性 -/
private theorem subMemStep {z:L2F L} (h: ∀ a, C.MsSetCell (z.step a)) (f:Lp ℝ 2 C.ν) (a:ℝ) :
    C.MsSetCell ((APF.RMA.box z (C.subMemL f)).step a) :=
  (C.sEqStep2 _).2 fun k =>
    (C.subMem10 k).stepA (fun b => (C.sEqStep2 _).1 (h b) k) (C.subMem11 k f) a
section MesProd
variable {z:L2F L} {μ:Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal: ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g:Lp ℝ 2 C.ν) {g':Ω → ℝ} (hg:Measurable g') (eg:g =ᵐ[C.ν] g')
include measurableSetReal hg eg
/-- 用外延性，把rankMes化为和 -/
private theorem subMemEqAdd:(APF.RMA.box z (C.subMemL g)).rankMes = μ.map fun p => p.2+g' p.1 := by
  have pair:rankMeas z (C.subMemL g) = μ.map fun p => (p.2, g' p.1) := mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.subMemEqCell g hg eg, inf_comm,
      ← measurableSetReal _ _ (exLogCard hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [mes9, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
/-- 用val控制μ.real -/
private theorem realLeCell (h: ∀ a, C.MsSetCell (z.step a)) {E:Set Ω} (hE:MeasurableSet E) (b:ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2+g' p.1} ≤ val (C.cell E ⊓ (APF.RMA.box z (C.subMemL g)).step b) := by
  have below: ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2+g' p.1} ≤ val (C.cell E ⊓ (APF.RMA.box z (C.subMemL g)).step (b-δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.realEqCell3 (C.subMemStep h g (b-δ))
    have := isFiniteMeasure_of_le C.ν le
    have sub61 := MsCompl.addBd149 (μ := μ) (ν := m) hg (b := b-δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at sub61
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) sub61
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((measurableSetReal F _ hF).le.trans ?_)
    refine le_trans (RLat.strictMonotoneLe (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := stepBd3 z (C.subMemL g) (b-δ-s) s
    rw [sub_add_cancel, C.subMemEqCell g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cellBd3 hF (exLogCard hg s) hs))).trans add
  have lim := ((MsCompl.tendstoGtReal (ρ := (APF.RMA.box z (C.subMemL g)).rankMes) b).sub_const
    (val ((APF.RMA.box z (C.subMemL g)).step b))).const_add (val (C.cell E ⊓ (APF.RMA.box z (C.subMemL g)).step b))
  simp only [rankstep, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos:(0:ℝ) < 1/(n+1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, RLat.subLeAdd (C.cell E) ((APF.RMA.box z (C.subMemL g)).anti (sub_le_self b pos.le))]
/-- 双向比较，把μ.real化为val -/
private theorem realEqCell2 (h: ∀ a, C.MsSetCell (z.step a)) {E:Set Ω} (hE:MeasurableSet E) (b:ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2+g' p.1} = val (C.cell E ⊓ (APF.RMA.box z (C.subMemL g)).step b) := by
  have sum:Measurable fun p:Ω × ℝ => p.2+g' p.1 := by fun_prop
  have inside := C.realLeCell measurableSetReal g hg eg h hE b
  have htOneVal9 := C.realLeCell measurableSetReal g hg eg h hE.compl b
  have parts := (MsCompl.addBd207 (C.isComplCell hE).disjoint ((APF.RMA.box z (C.subMemL g)).step b)).trans
    (RLat.strictMonotoneLe inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2+g' p.1}) (measurable_fst hE)
  rw [← rankstep, C.subMemEqAdd measurableSetReal g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl htOneVal9))))
end MesProd
/-- 选取μ满足IsFiniteMeasure -/
theorem realEqCell {z:L2F L} (h: ∀ a, C.MsSetCell (z.step a)): ∃ μ:Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.rankMes ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g:Lp ℝ 2 C.ν, rankMeas (C.subMemL f) (APF.RMA.box z (C.subMemL g)) = μ.map fun p => (f p.1, p.2+g p.1) := by
  choose m le hm using fun a => C.realEqCell3 (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti:Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((RLat.strictMonotoneLe (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := MsCompl.ici4 le anti (ρ := z.rankMes)
    (fun a => by rw [hm a _ .univ, C.hCellEqTop, inf_top_eq, rankstep]) (by rw [rankuniv, C.matEqRange])
  have fin:IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have measurableSetReal: ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (mesIciEq z fun a => ?_).symm, measurableSetReal, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, measurableSetReal _ _ .univ, C.hCellEqTop,
      top_inf_eq]
  obtain ⟨f', hf, efA⟩ := C.idealBd2 f
  obtain ⟨g', hg, eg⟩ := C.idealBd2 g
  have e:(fun p:Ω × ℝ => (f p.1, p.2+g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2+g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact efA.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine mesE _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.subMemEqCell f hf efA]
  exact C.realEqCell2 measurableSetReal g hg eg h (exLogCard hf a) b
/-- 改写证明subMem9 -/
theorem subMem9 {z:L2F L} (h: ∀ a, C.MsSetCell (z.step a)) (f g:Lp ℝ 2 C.ν) :
    (APF.RMA.box (APF.RMA.box z (C.subMemL f)) (C.subMemL g)) = (APF.RMA.box z (C.subMemL (f+g))) ∧ ∀ a, C.MsSetCell ((APF.RMA.box z (C.subMemL f)).step a) :=
  ⟨by rw [(C.subMem10 g).elimShiftEq (fun a => (C.sEqStep2 _).1 (h a) g) (C.subMem11 g f), subMemE],
    C.subMemStep h f⟩
/-- 由ν和fin构造tagA -/
def tagA {L':Type*} [CRL L'] (φ:BoundedLatticeHom L L') (hvAux: ∀ a, val (φ a) = val a):MsSpaceCell Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  hCellEqTop := by rw [C.hCellEqTop]; exact φ.map_top'
  hCellE E F hE hF := by rw [C.hCellE E F hE hF]; exact φ.map_inf' _ _
  hCell2 E F hE hF := by rw [C.hCell2 E F hE hF]; exact φ.map_sup' _ _
  hCellEqReal E hE := by rw [hvAux, C.hCellEqReal E hE]
/-- 由ν和fin构造comapSm -/
def comapSm {Ω':Type*} [MeasurableSpace Ω'] (π:Ω → Ω') (hπ:Measurable π):MsSpaceCell Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  hCellEqTop := C.hCellEqTop
  hCellE E F hE hF := C.hCellE _ _ (hπ hE) (hπ hF)
  hCell2 E F hE hF := C.hCell2 _ _ (hπ hE) (hπ hF)
  hCellEqReal E hE := by rw [C.hCellEqReal _ (hπ hE), map_measureReal_apply hπ hE]
end MsSpaceCell
end APF
end
end

/- P.M52006 -/
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace APF.ValBotCell
variable {B:Type*} [BooleanAlgebra B]
/-- 取满足I.IsPrime的子型 -/
def orderIdeal (B:Type*) [BooleanAlgebra B] := {I:Order.Ideal B // I.IsPrime}
/-- 用条件集定义logEqExp -/
def logEqExp (b:B):Set (orderIdeal B) := {I | b ∉ I.1}
/-- 将logEqExp的顶元值化为univ -/
theorem topEqUniv:logEqExp (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem
/-- 素幂滤过中logEqExp为空 -/
theorem botEqEmpty:logEqExp (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem
/-- 推出logEqExp a⊆logEqExp b -/
theorem lowerSubset {a b:B} (h:a ≤ b):logEqExp a ⊆ logEqExp b := fun I ha hb => ha (I.1.lower h hb)
/-- 用外延性，将logEqExp化为并 -/
theorem union17 (a b:B):logEqExp (a ⊔ b) = logEqExp a ∪ logEqExp b := by
  ext I
  simp only [logEqExp, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]
/-- 双向比较，将logEqExp化为交 -/
theorem inter5 (a b:B):logEqExp (a ⊓ b) = logEqExp a ∩ logEqExp b :=
  (subset_inter (lowerSubset inf_le_left) (lowerSubset inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2
/-- 推出logEqExp aᶜ=(logEqExp a)ᶜ -/
theorem isComplEqEq (a:B):logEqExp aᶜ = (logEqExp a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (inter5 _ _).symm.trans (by rw [inf_compl_eq_bot, botEqEmpty, bot_eq_empty])
  · exact (union17 _ _).symm.trans (by rw [sup_compl_eq_top, topEqUniv, top_eq_univ])
/-- 改写核对logEqExp的等式 -/
theorem rootEqEq (a b:B):logEqExp (a \ b) = logEqExp a \ logEqExp b := by
  rw [BooleanAlgebra.sdiff_eq a b, inter5, isComplEqEq, Set.sdiff_eq]
/-- 选取I使I∈logEqExp (b n) -/
theorem exOrderIdeal {b:ℕ → B} (anti:Antitone b) (ne: ∀ n, b n ≠ ⊥): ∃ I, ∀ n, I ∈ logEqExp (b n) := by
  let I₀:Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper:I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)
/-- 反证得b=⊥ -/
theorem bEqBot {b:B} (h:logEqExp b = ∅):b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exOrderIdeal (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)
/-- 改写得a≤b -/
theorem aLeB22 {a b:B} (h:logEqExp a ⊆ logEqExp b):a ≤ b :=
  sdiff_eq_bot_iff.1 (bEqBot (by rw [rootEqEq, Set.sdiff_eq_empty.2 h]))
/-- 双向比较证logEqExp为单射 -/
theorem injIdeal:Function.Injective (logEqExp:B → Set (orderIdeal B)) :=
  fun _ _ h => (aLeB22 h.le).antisymm (aLeB22 h.ge)
/-- 验证值域满足IsSetRing -/
theorem isSetRange:IsSetRing (range (logEqExp:B → Set (orderIdeal B))) where
  empty_mem := ⟨⊥, botEqEmpty⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, union17 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, rootEqEq a b⟩
/-- 赋予orderIdeal B可测结构 -/
instance:MeasurableSpace (orderIdeal B) := .generateFrom (range logEqExp)
/-- 推出MeasurableSet (logEqExp b) -/
theorem msSet11 (b:B):MeasurableSet (logEqExp b) := .basic _ ⟨b, rfl⟩
/-- 选取ν实现ν (logEqExp b)等式 -/
theorem univEqReal2 (v:B → ℝ≥0∞) (bot:v ⊥ = 0) (add: ∀ a b, Disjoint a b → v (a ⊔ b) = v a+v b)
    (fin: ∀ a, v a ≠ ∞): ∃ ν:Measure (orderIdeal B), ∀ b, ν (logEqExp b) = v b := by
  have inv: ∀ b:B, Function.invFun logEqExp (logEqExp b) = b := Function.leftInverse_invFun injIdeal
  let m:AddContent ℝ≥0∞ (range (logEqExp:B → Set (orderIdeal B))) :=
    isSetRange.addContent_of_union (fun s => v (Function.invFun logEqExp s))
      (by rw [← botEqEmpty, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← union17, inv, inv, inv]
        exact add a b (disjoint_iff.2 (bEqBot (by rw [inter5, h.inter_eq]))))
  have hm: ∀ b, m (logEqExp b) = v b := fun b => congrArg v (inv b)
  have sub:m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRange fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRange m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl:s = fun n => logEqExp (b n) := funext fun n => (hb n).symm
      have hAddEqZero:Antitone b := fun i j h => aLeB22 (anti h)
      obtain ⟨n, hn⟩: ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exOrderIdeal hAddEqZero ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((hAddEqZero hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRange.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRange.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩
section Cells
variable {L:Type*} [CRL L] (ι:BoundedLatticeHom B L)
/-- 选取ν满足IsFiniteMeasure -/
theorem isFinMesId2: ∃ ν:Measure (orderIdeal B), IsFiniteMeasure ν ∧ ∀ b, ν.real (logEqExp b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := univEqReal2 (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CRL.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := RLat.val_sup_add_val_inf (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CRL.val_bot,
        (add_zero)] at e
      rw [← ENNReal.ofReal_add (CRL.padicNonneg _) (CRL.padicNonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← topEqUniv, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CRL.padicNonneg _)]
variable {ι} (inj:Function.Injective ι) {ν:Measure (orderIdeal B)} [IsFiniteMeasure ν]
  (hν: ∀ b, ν.real (logEqExp b) = val (ι b))
include inj hν
omit [IsFiniteMeasure ν] in
/-- 改写证双向比较得a=b -/
theorem aEqB60 {a b:B} (h:logEqExp a =ᵐ[ν] logEqExp b):a = b := by
  have le: ∀ {a b:B}, logEqExp a ≤ᵐ[ν] logEqExp b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CRL.aEqBot ?_).trans ι.map_bot'.symm))
    rw [← hν, rootEqEq, Measure.real, ae_subset.1 h, ENNReal.toReal_zero]
  exact (le h.subset).antisymm (le h.symm.subset)
/-- 归纳得∃b,E=ᵐ[ν] logEqExp b -/
theorem eE23 (closed: ∀ b:ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E:Set (orderIdeal B)}
    (hE:MeasurableSet E): ∃ b, E =ᵐ[ν] logEqExp b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [botEqEmpty]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [isComplEqEq]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono:Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le: ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union: ⋃ n, logEqExp (b n) = ⋃ n, logEqExp (partialSups b n) := by
      refine (iUnion_mono fun n => lowerSubset (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => logEqExp (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, union17]
        exact union_subset ih (subset_iUnion (fun n => logEqExp (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => logEqExp (partialSups b n)) fun _ _ h => lowerSubset (mono h))
    have lim' := CRL.tendstoGtTop7 (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => lowerSubset (le n)) ?_
      (MeasurableSet.iUnion fun n => msSet11 _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le
omit hν in
/-- 反证证使C.cell E与ι b相等 -/
theorem cell7 (closed: ∀ b:ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C:MsSpaceCell (orderIdeal B) L, (∀ b, C.cell (logEqExp b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := isFinMesId2 ι
  have rep: ∀ E:Set (orderIdeal B), ∃ b, MeasurableSet E → E =ᵐ[ν] logEqExp b := fun E => by
    by_cases hE:MeasurableSet E
    · exact (eE23 inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq: ∀ {E:Set (orderIdeal B)} {b:B}, MeasurableSet E → E =ᵐ[ν] logEqExp b → r E = b := fun hE h =>
    aEqB60 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (msSet11 b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq (b := ⊤) .univ (by rw [topEqUniv]))).trans ι.map_top'
  · rw [uniq (hE.inter hF) (inter5 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (union17 (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells
end APF.ValBotCell
end
end

/- P.M71133 -/
section
open Filter Topology MeasureTheory
noncomputable section
namespace APF.ValBotCell
variable {L:Type*} [CRL L] {K:Sublattice L}
/-- 要求组合mem与mem'等条件 -/
structure SublatticeIsCompl (K:Sublattice L) (e e':L):Prop where
  mem:e ∈ K
  mem':e' ∈ K
  isCompl:IsCompl e e'
  cut: ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'
/-- 用和刻画S=S⊓e⊔S⊓e' -/
theorem addIff26 {S e e':L} (h:Disjoint e e'):S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e)+val (S ⊓ e') := by
  have add := RLat.val_sup_add_val_inf (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CRL.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (RLat.aEqB3 (sup_le inf_le_left inf_le_left) e.le).symm⟩
namespace SublatticeIsCompl
variable {e e' f f':L}
/-- 推出SublatticeIsCompl K e' e -/
theorem symm (h:SublatticeIsCompl K e e'):SublatticeIsCompl K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩
/-- 化简得SublatticeIsCompl K⊤⊥ -/
theorem top (hb: ⊥ ∈ K) (ht: ⊤ ∈ K):SublatticeIsCompl K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩
/-- 改写得S≤e' -/
theorem sBd16 (h:SublatticeIsCompl K e e') {S:L} (hS:S ∈ K) (d:Disjoint S e):S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right
/-- 改写证线性组合得f=e' -/
theorem fE31 (h:SublatticeIsCompl K e e') (hf:f ∈ K) (c:IsCompl e f):f = e' := by
  refine RLat.aEqB3 (h.sBd16 hf c.disjoint.symm) ?_
  have h₁ := RLat.val_sup_add_val_inf e f
  have h₂ := RLat.val_sup_add_val_inf e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith
/-- 素幂滤过中有f'≤e' -/
theorem normLeSingle (h:SublatticeIsCompl K e e') (g:SublatticeIsCompl K f f') (le:e ≤ f):f' ≤ e' :=
  h.sBd16 g.mem' (g.isCompl.disjoint.symm.mono_right le)
/-- 改写得(S⊔T)⊓e=S⊓e⊔T⊓e -/
theorem supSupSupCutEq (h:SublatticeIsCompl K e e') {S T:L} (hS:S ∈ K) (hT:T ∈ K):(S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split:S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]
/-- 化简传递SublatticeIsCompl条件 -/
theorem degLeN (h:SublatticeIsCompl K e e') (g:SublatticeIsCompl K f f'):SublatticeIsCompl K (e ⊓ f) (e' ⊔ f') := by
  have part:(e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.supSupSupCutEq h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut: ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top: ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm
/-- 验证e满足SublatticeIsCompl -/
theorem smEqTop (h:SublatticeIsCompl K e e') (g:SublatticeIsCompl K f f'):SublatticeIsCompl K (e ⊔ f) (e' ⊓ f') := (h.symm.degLeN g.symm).symm
/-- 构造SublatticeIsCompl所需见证 -/
theorem antiAntitone (closed:RLat.isAlgIsRing (K:Set L) ⊆ K) {e e':ℕ → L} (h: ∀ n, SublatticeIsCompl K (e n) (e' n))
    (mono:Monotone e):SublatticeIsCompl K (⨆ n, e n) (⨅ n, e' n) := by
  have anti:Antitone e' := fun m n l => (h m).normLeSingle (h n) (mono l)
  have compl:IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CRL.infLeInfLeftBdEq mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CRL.supLeSupLeftSupLeSupRightEq anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (addIff26 compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CRL.tendstoGtTop7 mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [RLat.supInfCommEq, RLat.subE3 (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CRL.tendstoGtTop6 anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [RLat.subE3 (iInf_le e' n)]; linarith⟩
  · have up := CRL.tendstoGtTop7 (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CRL.tendstoGtTop6 (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CRL.infLeInfLeftBdEq mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (addIff26 (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end SublatticeIsCompl
/-- 以存在条件刻画sublatAux -/
def sublatAux (K:Sublattice L):Sublattice L where
  carrier := {e | ∃ e', SublatticeIsCompl K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.smEqTop g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.degLeN g⟩
/-- 推出⨅ n,e n∈sublatAux K -/
theorem sublatMem (closed:RLat.isAlgIsRing (K:Set L) ⊆ K) {e:ℕ → L} (h: ∀ n, e n ∈ sublatAux K)
    (anti:Antitone e): ⨅ n, e n ∈ sublatAux K := by
  choose e' he using h
  exact ⟨_, (SublatticeIsCompl.antiAntitone closed (fun n => (he n).symm) fun m n l => (he n).normLeSingle (he m) (anti l)).symm⟩
/-- 选取Ω满足MeasurableSet -/
theorem sublatAux3.{u} {L:Type u} [CRL L] {K:Sublattice L} (hb: ⊥ ∈ K) (ht: ⊤ ∈ K)
    (closed:RLat.isAlgIsRing (K:Set L) ⊆ K): ∃ (Ω:Type u) (_:MeasurableSpace Ω) (C:MsSpaceCell Ω L),
      (∀ e ∈ sublatAux K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.MsSetCell S := by
  let _:BoundedOrder (sublatAux K) := Subtype.boundedOrder ⟨_, (SublatticeIsCompl.top hb ht).symm⟩ ⟨_, SublatticeIsCompl.top hb ht⟩
  let _:DistribLattice (sublatAux K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.supSupSupCutEq hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have:ComplementedLattice (sublatAux K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (sublatAux K)
  let ι:BoundedLatticeHom (sublatAux K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := cell7 (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, SublatticeIsCompl.antiAntitone closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, msSet11 (⟨e, he⟩:sublatAux K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.isComplCell hE
  rw [h₁, h₂] at compl ⊢
  exact he.fE31 hf.mem compl ▸ he.cut S hS
end APF.ValBotCell
end
end

/- P.M86611 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.ValBotCell
variable {L:Type*} [CRL L]
/-- 推出⨅ n,x.step (u n)=x.step a -/
theorem step60 (x:L2F L) {u:ℕ → ℝ} {a:ℝ} (lt: ∀ n, u n < a) (lim:Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)
/-- 由le_antisymm推得stepEqIoi -/
theorem stepEqIoi (x:L2F L) {u:ℕ → ℝ} {a:ℝ} (lt: ∀ n, a < u n) (lim:Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)
/-- 把下确界化为x.step a -/
theorem step76 (x:L2F L) (a:ℝ): ⨅ q:{q:ℚ // (q:ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)
/-- 素幂滤过中下确界为底元 -/
theorem stepEqBot11 (x:L2F L): ⨅ n:ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)
/-- 素幂滤过中上确界为顶元 -/
theorem stepEqTop8 (x:L2F L): ⨆ n:ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))
/-- 由单调性得x.step a∈sublatAux K -/
theorem stepMemSublat {K:Sublattice L} (closed:RLat.isAlgIsRing (K:Set L) ⊆ K) {x x':L2F L} (h:L2F.IsOpp x x')
    (hx: ∀ a, x.step a ∈ K) (hx': ∀ a, x'.step a ∈ K) (comapBdL: ∀ S ∈ K, L2F.PairingsAt x x' S) (a:ℝ) :
    x.step a ∈ sublatAux K := by
  have dense:Dense {t | 0 < x.rankMes {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← step60 x (fun n => (mem n).1) lim]
  refine sublatMem closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null:x.rankMes {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.isComplMap null, fun S hS => (h.sEqStep2 S).1 (comapBdL S hS) _ null⟩
section Cells
variable {Ω:Type*} [MeasurableSpace Ω] (C:MsSpaceCell Ω L)
/-- 把C.cell化为下确界 -/
theorem cell10 {ι:Type*} [Countable ι] [Nonempty ι] {E:ι → Set Ω}
    (hE: ∀ i, MeasurableSet (E i)):C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cellE fun n => hE _, ← he.iInf_comp]
/-- 改写得C.ν E=0 -/
theorem valEqZero544 {E:Set Ω} (hE:MeasurableSet E) (h:C.cell E = ⊥):C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.hCellEqReal E hE, h, CRL.val_bot])
/-- 双向比较得C.cell F=C.cell Eᶜ -/
theorem cell9 {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:IsCompl (C.cell E) (C.cell F)):C.cell F = C.cell Eᶜ := by
  have h₁:C.ν (E ∩ F) = 0 := valEqZero544 C (hE.inter hF) (by rw [C.hCellE E F hE hF, h.inf_eq_bot])
  have h₂:C.ν (E ∪ F)ᶜ = 0 := valEqZero544 C (hE.union hF).compl (by
    have c := C.isComplCell (hE.union hF)
    rw [C.hCell2 E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cellBd hF hE.compl ?_).antisymm (C.cellBd hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE
/-- 选取函数g满足Measurable -/
theorem eEqStep (x:L2F L) (hx: ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g:Ω → EReal, Measurable g ∧ ∀ a:ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E measGt cell using hx
  refine ⟨fun ω => ⨅ q:ℚ, if ω ∈ E q then ⊤ else ((q:ℝ):EReal),
    .iInf fun q => .ite (measGt q) measurable_const measurable_const, fun a => ?_⟩
  have:Nonempty {q:ℚ // (q:ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← step76]
  simp only [← cell]
  rw [← cell10 C fun q:{q:ℚ // (q:ℝ) < a} => measGt q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq:ω ∈ E q <;> simp [hq]
/-- 选取函数f满足Measurable -/
theorem smEqDep (x:L2F L) (hx: ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f:Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, measGt, cell⟩ := eEqStep C x hx
  have hMsEqSetLe: ∀ a:ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const measGt
  have high:C.ν (⋂ n:ℕ, {ω | ((n:ℝ):EReal) ≤ g ω}) = 0 :=
    valEqZero544 C (.iInter fun n => hMsEqSetLe n) (by
      simp only [C.cellE fun n:ℕ => hMsEqSetLe n, cell, stepEqBot11])
  have low:C.ν (⋃ n:ℕ, {ω | ((-n:ℝ):EReal) ≤ g ω})ᶜ = 0 :=
    valEqZero544 C (MeasurableSet.iUnion fun n:ℕ => hMsEqSetLe (-n)).compl (by
      have c := C.isComplCell (MeasurableSet.iUnion fun n:ℕ => hMsEqSetLe (-n))
      simp only [C.cell2 fun n:ℕ => hMsEqSetLe (-n), cell, stepEqTop8] at c
      exact eq_bot_of_top_isCompl c)
  have real: ∀ᵐ ω ∂C.ν, ((g ω).toReal:EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, measGt.ereal_toReal, fun a => ?_⟩
  have hMsEqSetLe2:MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const measGt.ereal_toReal
  rw [← cell]
  refine (C.cellBd hMsEqSetLe2 (hMsEqSetLe a) ?_).antisymm (C.cellBd (hMsEqSetLe a) hMsEqSetLe2 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)
/-- 将cell值化为x'.step a -/
theorem cellEqStep {x x':L2F L} (h:L2F.IsOpp x x') (hx': ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f:Ω → ℝ} (measGt:Measurable f) (cell: ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a:ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hMsEqSetLe: ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const measGt
  have compl := (h.symm.isComplIoi a).symm
  rw [← stepEqIoi x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell2 hMsEqSetLe] at compl
  rw [← e, cell9 C (.iUnion hMsEqSetLe) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells
/-- 选取函数C满足C.MsSetCell -/
theorem cellIff {J:Type} {x x':J → L2F L} (h:L2F.TopConst x x') :
    ∃ C:MsSpaceCell (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, L2F.PairingsAt (x j) (x' j) S) → C.MsSetCell S := by
  have weierstrassPE := fun j => (h.topA j).supInc
  let K:Sublattice L :=
    { carrier := {S | ∀ j, L2F.PairingsAt (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (weierstrassPE j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (weierstrassPE j).2.2.2.1 (hS j) (hT j) }
  have closed:RLat.isAlgIsRing (K:Set L) ⊆ K := fun S hS j =>
    (weierstrassPE j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem: ∀ j a, (x j).step a ∈ K := fun j a i => (h.comapBdL i j).1 a
  have mem': ∀ j a, (x' j).step a ∈ K := fun j a i => (h.comapBdL i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := sublatAux3 (K := K) (fun j => (weierstrassPE j).1) (fun j => (weierstrassPE j).2.1) closed
  have step := fun j a => cells _ (stepMemSublat closed (h.topA j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have step8 := fun j a =>
    cells _ (stepMemSublat closed (h.topA j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f measGt cell using fun j => smEqDep C (x j) (step j)
  exact ⟨C.comapSm (fun ω j => f j ω) (Measurable.of_eval measGt),
    fun j a => ⟨cell j a, cellEqStep C (h.topA j) (step8 j) (measGt j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval measGt hE)⟩
end APF.ValBotCell
end
end

/- P.M54727 -/
section
open MeasureTheory
noncomputable section
namespace APF.ComplUnion
universe u
open SMS SMS.Sub FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {Ω:Type*} [MeasurableSpace Ω] (C:MsSpaceCell Ω (M.Sub Unit))
/-- 选取函数e满足Sub.sub3 -/
theorem saEqSub: ∃ e:Set Ω → M.toSMS.saEnd, ∀ E, MeasurableSet E →
    e E*e E = e E ∧ Sub.sub3 (e E) ⊤ = C.cell E ∧ Sub.sub3 (1-e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE:MeasurableSet E) => mulEqSub (C.isComplCell hE)
  exact ⟨fun E => if hE:MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩
/-- 逐点得f=g -/
theorem fEqG27 {E F:Set Ω} (hE:MeasurableSet E) (hF:MeasurableSet F) {f g:M.toSMS.saEnd}
    (h: ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())):f = g := by
  have part: ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ sub18 (f-g) ⊥ :=
    fun G hG s t x hx => iffIffSub2.2 (subIff3.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have mulReal: ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ sub18 (f-g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.hCell2 _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← subIff8, ← le_bot_iff, galConnectionSub, ← (C.isComplCell hE).sup_eq_top]
  exact sup_le (mulReal E hE (.inl subset_rfl)) (mulReal _ hE.compl (.inr subset_rfl))
section cellA8
variable {C} {e:Set Ω → M.toSMS.saEnd} (he: ∀ E, MeasurableSet E →
  e E*e E = e E ∧ Sub.sub3 (e E) ⊤ = C.cell E ∧ Sub.sub3 (1-e E) ⊤ = C.cell Eᶜ)
  {E F G:Set Ω} {x:Unit → M.W}
include he
/-- 推出(e E).1 (x ())=x () -/
theorem cellBdEventuallyLEEq (hE:MeasurableSet E) (hG:MeasurableSet G) (hx:x ∈ (C.cell G).1) (h:G ⊆ E) :
    (e E).1 (x ()) = x () :=
  linFunEq3 (he E hE).1 ((he E hE).2.1.ge (C.cellBd hG hE h.eventuallySubset hx)) ()
/-- 改写得(e E).1 (x ())=0 -/
theorem valEqZero563 (hE:MeasurableSet E) (hG:MeasurableSet G) (hx:x ∈ (C.cell G).1) (h:G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  valEqZero272 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cellBd hG hE.compl h.eventuallySubset hx)) ()
/-- 商与分次中有e Set.univ=1 -/
theorem univEqOne3:e Set.univ = 1 :=
  fEqG27 C .univ .univ fun G hG _ _ _ hx => cellBdEventuallyLEEq he .univ hG hx G.subset_univ
/-- 改写得e (E ∩ F)=e E*e F -/
theorem interEqMul (hE:MeasurableSet E) (hF:MeasurableSet F):e (E ∩ F) = e E*e F := by
  refine fEqG27 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [cellBdEventuallyLEEq he hF hG hx t]
    obtain s | s := s
    · rw [cellBdEventuallyLEEq he hE hG hx s, cellBdEventuallyLEEq he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [valEqZero563 he hE hG hx s,
        valEqZero563 he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [valEqZero563 he hF hG hx t, map_zero,
      valEqZero563 he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]
/-- 改写得e (E ∪ F)=e E+e F -/
theorem unionEqAdd4 (hE:MeasurableSet E) (hF:MeasurableSet F) (h:Disjoint E F):e (E ∪ F) = e E+e F := by
  refine fEqG27 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ())+(e F).1 (x ())
  obtain s | s := s
  · rw [cellBdEventuallyLEEq he hE hG hx s, valEqZero563 he hF hG hx (s.trans h.subset_compl_right), add_zero,
      cellBdEventuallyLEEq he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [valEqZero563 he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [cellBdEventuallyLEEq he hF hG hx t, cellBdEventuallyLEEq he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [valEqZero563 he hF hG hx t, valEqZero563 he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]
/-- 用量化式刻画C.MsSetCell -/
theorem subLeS2 (S:M.Sub Unit):C.MsSetCell S ↔ ∀ E, MeasurableSet E → Sub.sub3 (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [subIff10 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end cellA8
end APF.ComplUnion
end
end

/- P.M09775 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι:Type} [Fintype ι]
open RMA
/-- 选取e满足SMS.Sub.sub3 -/
theorem iccIff {x x':M.F} (h:L2F.IsOpp x x') (a:ℝ) (ha:x.rankMes {a} = 0) :
    ∃ e:M.toSMS.saEnd, e*e = e ∧ SMS.Sub.sub3 e ⊤ = x.step a ∧ SMS.Sub.sub3 (1-e) ⊤ = x'.step (-a) :=
  SMS.mulEqSub (h.isComplMap ha)
/-- 用量化式刻画L2F.PairingsAt -/
theorem sEqStep {x x':M.F} (h:L2F.IsOpp x x') (_hm:x.mom1 = 0) (S:M.Sub Unit):L2F.PairingsAt x x' S ↔
    ∀ a, x.rankMes {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.sEqStep2 S
/-- 用秩定义rkLeMinpoly -/
def rkLeMinpoly (f:M.toSMS.saEnd):ℝ := rank (SMS.Sub.sub3 f (⊤ : M.Sub Unit))
/-- 推出0≤rkLeMinpoly f -/
theorem valNonneg36 (f:M.toSMS.saEnd):0 ≤ rkLeMinpoly f := ENNReal.toReal_nonneg
/-- 改写得rkLeMinpoly f=0↔f=0 -/
theorem iffSubIffSub2 {f:M.toSMS.saEnd}:rkLeMinpoly f = 0 ↔ f = 0 :=
  ⟨fun h => ComplUnion.subIff8.1 (CRL.aEqBot (L := M.Sub Unit) h.le),
    fun h => by rw [rkLeMinpoly, ComplUnion.subIff8.2 h, rank_bot]⟩
/-- 证rkLeMinpoly对加法次可加 -/
theorem addLeS (f g:M.toSMS.saEnd):rkLeMinpoly (f+g) ≤ rkLeMinpoly f+rkLeMinpoly g :=
  (powSucc (SMS.Sub.addBd11 f g ⊤)).trans (ComplUnion.addBd38 _ _)
/-- -f换成f不改变rkLeMinpoly -/
theorem subBdSubmSysEq (f:M.toSMS.saEnd):rkLeMinpoly (-f) = rkLeMinpoly f := by rw [rkLeMinpoly, ComplUnion.negLeAntisymmEq, rkLeMinpoly]
/-- 用valNonneg51推出rkLeMinpoly -/
theorem mulBd19 (f g:M.toSMS.saEnd):rkLeMinpoly (f*g) ≤ rkLeMinpoly f ∧ rkLeMinpoly (f*g) ≤ rkLeMinpoly g :=
  ⟨powSucc (ComplUnion.subBd9 f g), by rw [rkLeMinpoly, SMS.Sub.mul15]; exact ComplUnion.valNonneg51 f _⟩
/-- 证明rkLeMinpoly保持加法 -/
theorem add145 {e e':M.toSMS.saEnd} (he:e*e = e) (heAux:e'*e' = e') (h:e*e' = 0)
    (h':e'*e = 0):rkLeMinpoly (e+e') = rkLeMinpoly e+rkLeMinpoly e' := by
  obtain ⟨sup, inf⟩ := ComplUnion.sub71 (ι := Unit) he heAux h h'
  rw [rkLeMinpoly, rkLeMinpoly, rkLeMinpoly, ← rankinf, ← sup, inf, rank_bot, add_zero]
/-- 用基数控制RLat.rkDist -/
theorem subLeCard (f g:M.toSMS.saEnd) (S:M.Sub ι) :
    RLat.rkDist (S.sub3 f:M.Sub ι) (S.sub3 g) ≤ 2*Fintype.card ι*rkLeMinpoly (f-g) := by
  have h₁:_ ≤ _*rkLeMinpoly (f-g) := ComplUnion.relLeCard f g S
  have h₂:_ ≤ _*rkLeMinpoly (g-f) := ComplUnion.relLeCard g f S
  rw [← neg_sub, subBdSubmSysEq] at h₂
  rw [RLat.rel2]
  linarith
/-- 选取g满足Tendsto -/
theorem tendstoGtSubmSys2 (f:ℕ → M.toSMS.saEnd)
    (h: ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (SMS.Sub.sub3 (f m-f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g:M.toSMS.saEnd, Tendsto (fun n => rank (SMS.Sub.sub3 (f n-g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  ComplUnion.exLimSig f h
/-- 定义addSeminorm -/
private def addSeminorm (M:FMS.{u} R):AddGroupSeminorm M.toSMS.saEnd := {
  toFun := rkLeMinpoly
  map_zero' := iffSubIffSub2.2 rfl, add_le' := addLeS
  neg' := subBdSubmSysEq }
/-- 选取g满足Tendsto -/
theorem tendstoGtTop16 {J:Type*} (f:J → M.toSMS.saEnd) (h:Summable fun j => rkLeMinpoly (f j)) :
    ∃ g:M.toSMS.saEnd, Tendsto (fun s:Finset J => rkLeMinpoly (∑ j ∈ s, f j-g)) atTop (𝓝 0) := by
  let := (addSeminorm M).toSeminormedAddCommGroup
  have:CompleteSpace M.toSMS.saEnd := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (tendstoGtSubmSys2 a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
/-- 选取φ满足SubAppH -/
theorem app12 (f:M.toSMS.saEndˣ) :
    ∃ φ:M.toSMS.Hom M.toSMS, SubAppH φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.sub3 f.1 := by
  obtain ⟨φ, hφ⟩ := SMS.app12 f
  have inj:Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, ComplUnion.addZero2 inj], hφ⟩
/-- 使e Set.univ与1相等 -/
theorem smsLeS {Ω:Type*} [MeasurableSpace Ω] (C:MsSpaceCell Ω (M.Sub Unit)) :
    ∃ e:Set Ω → M.toSMS.saEnd, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E*e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E+e F) ∧
      (∀ E, MeasurableSet E → SMS.Sub.sub3 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.MsSetCell S ↔ ∀ E, MeasurableSet E → SMS.Sub.sub3 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := ComplUnion.saEqSub C
  exact ⟨e, ComplUnion.univEqOne3 he, fun _ _ => ComplUnion.interEqMul he, fun _ _ => ComplUnion.unionEqAdd4 he, fun E hE => (he E hE).2.1,
    ComplUnion.subLeS2 he⟩
/-- 验证sub49满足L2F.PairingsAt -/
theorem genXE {x x':M.F} (h:L2F.IsOpp x x') {𝒰:Set (M.Sub Unit)} (h𝒰: ∀ U ∈ 𝒰, L2F.PairingsAt x x' U)
    {S:M.Sub ι} (hS:SMS.GeneratedBy 𝒰 ι S):L2F.PairingsAt (sub49 ι x) (sub49 ι x') S := ComplUnion.genXE h h𝒰 hS
/-- 子模系中有sub49 Unit x=x -/
theorem xE28 (x:M.F):sub49 Unit x = x := ComplUnion.xE28 x
end FMS
end APF
end
end

/- P.M64333 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MsCompl
variable {Ω:Type*} [MeasurableSpace Ω] {L:Type*} [CRL L]
/-- 改写得MemLp g 2 C.ν -/
theorem memLp3 (C:MsSpaceCell Ω L) {g:Ω → ℝ} (hg:Measurable g) {x:L2F L}
    (h: ∀ a, C.cell {ω | a ≤ g ω} = x.step a):MemLp g 2 C.ν := by
  have law:x.rankMes = C.ν.map g := L2F.mesIciEq x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.hCellEqReal _ (hg measurableSet_Ici)).symm
  exact (law ▸ L2F.memLpA x:MemLp (fun a:ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable
/-- 选取f满足C.subMemL -/
theorem fEqSubMem (C:MsSpaceCell Ω L) {g:Ω → ℝ} (hg:Measurable g) {x x':L2F L}
    (h: ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f:Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.subMemL f = x ∧ C.subMemL (-f) = x' := by
  have mem := memLp3 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, L2F.ext (funext fun a => ?_), L2F.ext (funext fun a => ?_)⟩
  · exact (C.subMemEqCell _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.subMemEqCell _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2
end APF.MsCompl
end
end

/- P.M56375 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
open RMA
/-- 选取函数C满足C.MsSetCell -/
theorem TopConst.cellIff {J:Type} [Countable J] {x x':J → L2F L} (h:TopConst x x') :
    ∃ C:MsSpaceCell (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, PairingsAt (x j) (x' j) S) → C.MsSetCell S := ValBotCell.cellIff h
/-- 选取函数ν满足Isometry -/
theorem TopConst.strictEqUniv {J:Type} [Fintype J] {x x':J → L2F L} (h:TopConst x x') :
    ∃ (ν:Measure (J → ℝ)) (_:IsFiniteMeasure ν) (subMemL:Lp ℝ 2 ν → L2F L), Isometry subMemL ∧
      (∀ f g, subMemL (f+g) = (APF.RMA.box (subMemL f) (subMemL g))) ∧ (∀ (c:ℝ≥0) f, subMemL ((c:ℝ) • f) = c • subMemL f) ∧
      (∀ j, ∃ f:Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ subMemL f = x j ∧ subMemL (-f) = x' j) ∧
      (∀ f, (subMemL f).rankMes = ν.map f) ∧
      ∀ S, (∀ j, PairingsAt (x j) (x' j) S) → ∀ f, PairingsAt (subMemL f) (subMemL (-f)) S := by
  obtain ⟨C, coord, comapBdL⟩ := h.cellIff
  exact ⟨C.ν, C.fin, C.subMemL, C.isoSubMem, C.subMemE, C.subMemE2,
    fun j => MsCompl.fEqSubMem C (measurable_pi_apply j) (coord j), C.subMem6,
    fun S hS => (C.sEqStep2 S).1 (comapBdL S hS)⟩
/-- 选取f满足C.subMemL -/
theorem univLeAdd {J:Type} {x x':J → L2F L} (C:MsSpaceCell (J → ℝ) L)
    (h: ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j:J) :
    ∃ f:Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.subMemL f = x j ∧ C.subMemL (-f) = x' j :=
  MsCompl.fEqSubMem C (measurable_pi_apply j) (h j)
end L2F
end APF
end
end

/- P.M18542 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 推出A.sub3 f≤B.sub3 f -/
theorem Sub.monotoneLLe (f:M.saEnd) {A B:M.Sub ι} (h:A ≤ B):A.sub3 f ≤ B.sub3 f :=
  Submodule.map_mono h
/-- 要求函数属于S.1 -/
def Sub.DerMid (f:Module.End R M.W) (S:M.Sub ι):Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1
omit [Fintype κ] in
/-- 逐点证arAct与fun换序 -/
theorem arAct32 (f:Module.End R M.W) (t:Matrix κ ι R) (x:ι → M.W) :
    arAct M.W t (fun i => f (x i)) = fun k => f (arAct M.W t x k) := by
  funext k
  simp [arEqSum]
/-- 对hS归纳得S.DerMid f -/
theorem GeneratedBy.midNumbers {𝒰:Set (M.Sub Unit)} {f:Module.End R M.W} (h: ∀ U ∈ 𝒰, U.DerMid f) {S:M.Sub ι}
    (hS:GeneratedBy 𝒰 ι S):S.DerMid f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.subIff3.1 hx, Sub.subIff3]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.addIff3.1 hx
    exact Sub.addIff3.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, arAct32 f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.sysActIff, arAct32]
    exact a _ hx
/-- 用S.DerMid e.1刻画并 -/
theorem Sub.subIff35 {e:M.saEnd} (he:e*e = e) (S:M.Sub ι) :
    S = (S ⊓ Sub.sub3 e ⊤) ⊔ (S ⊓ Sub.sub3 (1-e) ⊤) ↔ S.DerMid e.1 := by
  have idem: ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.addIff3.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.addIff3.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1-e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end SMS
namespace FMS
open RMA SMS
variable {R:Type} [CommRing R] {M N:FMS.{u} R} {ι:Type} [Fintype ι]
/-- 逐点证核对sub3对秩的影响 -/
theorem subE128 {f:M.toSMS.saEnd} (hf:Function.Injective f.1) (S:M.Sub Unit) :
    rank (S.sub3 f:M.Sub Unit) = rank S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G:M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.comap (selA R Sum.inl)
  have hG: ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _:Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.comapSmIff2
  have left:G.map (selA R Sum.inl) = S := Sub.ext fun y => Sub.selIff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right:G.map (selA R Sum.inr) = S.sub3 f := Sub.ext fun y => Sub.selIff.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero: ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have hSubEqLeBotIff:G ⊓ Sub.comap (selA R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.subIff3.1 (Sub.comapSmIff2.1 hx.2)) ())
  have hSubEqLeBotIff_2:G ⊓ Sub.comap (selA R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.subIff3.1 (Sub.comapSmIff2.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := rankMapKer (selA R Sum.inl) G
  have h₂ := rankMapKer (selA R Sum.inr) G
  rw [left, hSubEqLeBotIff] at h₁
  rw [right, hSubEqLeBotIff_2] at h₂
  linarith
/-- 选取函数φ满足Isometry -/
theorem isoIffStep {f:M.toSMS.saEnd} (hf:Function.Bijective f.1): ∃ φ:M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).DerMid f.1 := by
  have top:Sub.sub3 f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf: ∀ A B:M.Sub Unit, Sub.sub3 f (A ⊓ B) = A.sub3 f ⊓ B.sub3 f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F:M.Sub Unit →o M.Sub Unit := ⟨Sub.sub3 f, fun _ _ => Sub.monotoneLLe f⟩
  refine ⟨L2F.mapRank F (subE128 hf.1) top, Isometry.of_dist_eq (L2F.dist30 F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine L2F.ext (funext fun a => aEqB4 ?_ (subE128 hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx
section genCl
variable {𝒰 𝒰':Set (M.Sub Unit)} {𝒱:Set (N.Sub Unit)}
/-- 改写得S∈M.genCl 𝒰 ι -/
theorem sMem3 {S:M.Sub ι} (h:GeneratedBy 𝒰 ι S):S ∈ M.genCl 𝒰 ι := fun ε hε => ⟨S, h, by rwa [RLat.valEqZero30]⟩
/-- 线性组合得S∈M.genCl 𝒰 ι -/
theorem sMem9 {S:M.Sub ι} (h: ∀ ε > 0, ∃ T ∈ M.genCl 𝒰 ι, RLat.rkDist S T < ε):S ∈ M.genCl 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [RLat.relBd4 S T B]⟩
/-- M.genCl包含于M.genCl -/
theorem impSubset (h:𝒰 ⊆ 𝒰'):M.genCl 𝒰 ι ⊆ M.genCl 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩
variable {φ:M.toSMS.Hom N.toSMS} (hφ: ∀ S:M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ
/-- 用RLat.rkDist S T控制RLat.rkDist -/
theorem subApp (S T:M.Sub ι):RLat.rkDist (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ RLat.rkDist S T :=
  RLat.subBd4 (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T
/-- 推出φ.app ι S∈N.genCl 𝒱 ι -/
theorem appMem2 (h: ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S:M.Sub ι} (hS:S ∈ M.genCl 𝒰 ι):φ.app ι S ∈ N.genCl 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.matNeAbs (fun U hU => .gen (h U hU)) hB.1, (subApp hφ S B).trans_lt hB.2⟩
end genCl
section stepCan
variable {x x':M.F} (h:L2F.IsOpp x x') (hm:x.mom1 = 0)
include h hm
/-- 改写证使乘e的积与e相等 -/
theorem subIff33: ∃ E:Set M.toSMS.saEnd, (∀ e ∈ E, e*e = e) ∧
    ∀ S:M.Sub Unit, L2F.PairingsAt x x' S ↔ ∀ e ∈ E, S.DerMid e.1 := by
  choose e he h₁ h₂ using iccIff h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [sEqStep h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.subIff35 (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.subIff35 (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)
/-- 改写得L2F.PairingsAt x x' S -/
theorem subIffSubset {𝒰:Set (M.Sub Unit)} (h𝒰: ∀ U ∈ 𝒰, L2F.PairingsAt x x' U) {S:M.Sub Unit}
    (hS:S ∈ M.genCl 𝒰 Unit):L2F.PairingsAt x x' S := by
  obtain ⟨E, -, hE⟩ := subIff33 h hm
  refine (cl6 x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε^2) (by positivity)
  refine ⟨L2F.ofLatEl B, (hE B).2 fun e he => hB.midNumbers fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← L2F.dist19] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end stepCan
/-- 逐点传递L2F.stepCan条件 -/
theorem projA3 {K:Type} [Field K] {M:FMS.{u} K} {α:K} (h₀:α ≠ 0) (h₁:α ≠ 1) {n n' m m' y:M.F}
    (h:L2F.IsOpp n n') (hn:n.mom1 = 0) (hm:L2F.IsOpp m m') (km:L2F.stepCan n n' m) (idemA:L2F.stepCan n n' m')
    (grpOverEqSpan:L2F.stepCan n n' y):L2F.stepCan n n' (CAT0.proj {z | BindD m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := subIff33 h hn
  refine fun a => (hE _).2 fun e he => ?_
  have eeImpl: ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f:M.toSMS.saEnd := 1+(α-1) • e
  have hf: ∀ w, f.1 w = w+(α-1) • e.1 w := fun _ => rfl
  have bij:Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w+(α⁻¹-1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, map_smul, eeImpl] <;> match_scalars <;> field_simp <;> ring
  have midNumbers: ∀ S:M.Sub Unit, S.DerMid f.1 ↔ S.DerMid e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α-1) (hS x hx))⟩
    convert S.1.smul_mem (α-1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := isoIffStep bij
  have comapBd: ∀ z, L2F.stepCan n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (midNumbers _).2 ((hE _).1 (hz b) e he)
  have zero:φ 0 = 0 := comapBd 0 ((h.sEqStep 0).2 (evalIff_2 n n'))
  have cc := clProj hm
  have hp:BindD m m' (CAT0.proj {z | BindD m m' z} y) := CAT0.projMem cc y
  refine (midNumbers _).1 ((fix _).1 (CAT0.pEqProj cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, BindD, ← comapBd m km, ← comapBd m' idemA, mat120 iso zero, mat120 iso zero, comapBd m km,
      comapBd m' idemA]
  · nth_rw 1 [← comapBd y grpOverEqSpan]
    exact (iso.dist_eq _ _).le
end FMS
end APF
end
end

/- P.M48627 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 分类得∫ ω,f ω*F (G ω)∂ν=0 -/
theorem intEqZero2 {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} {f:Ω → ℝ}
    {G:Ω → ℝ × ℝ} (hf:Measurable f) (int:Integrable f ν) (hG:Measurable G)
    (h: ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F:ℝ × ℝ → ℝ} (hF:Measurable F)
    (isIntIff:Integrable (fun ω => f ω*F (G ω)) ν): ∫ ω, f ω*F (G ω) ∂ν = 0 := by
  let part:(Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have intAux9: ∀ u, Measurable u → ∀ F:ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0*F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split: ∀ F:ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω*F (G ω)) ν →
      ∫ ω, f ω*F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom: ∀ u:Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0*F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [intAux9 f hf F hF, intAux9 (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin: ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have:IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq:part f = part (-f) := L2F.genSpaceEq fun a b => by
    have hs:MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e: ∀ ω, f ω*(Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω:G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF isIntIff, eq, sub_self]
namespace L2F
open RMA
variable {L:Type*} [CRL L]
/-- 反证得f a=0 -/
private theorem valEqZero451 {f:ℝ → ℝ} (ae:f =ᵐ[volume] 0) {a:ℝ}
    (cont:Tendsto f (𝓝[<] a) (𝓝 (f a))):f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNeA
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNeA b hb) ae
  simp [hl.not_ge] at this
/-- 化简证cPair为零 -/
theorem matEqZero44 {x y:L2F L} (hx:x.mom1 = 0) (h: ∀ a, 0 ≤ cPair (ofLatEl (y.step a)) x) (h0:cPair y x = 0)
    (a:ℝ):cPair (ofLatEl (y.step a)) x = 0 := by
  have int := intgGtStep2 y x
  rw [integrableEqStep] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact valEqZero451 ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((contGtMat.comp (Continuous.prodMk_left x)).tendsto _).comp (tendstoGtStep3 y a))
/-- 分类，把rankMes化为积 -/
theorem mul105 (c:ℝ≥0) (x:L2F L):(c • x).rankMes = x.rankMes.map fun t:ℝ => c*t :=
  mesIciEq _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [RMA.valEqZero3, stepEqBot]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, rankuniv, totalRank]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, CRL.val_bot]
    · rw [stepBd hc, ← rankstep, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]
/-- 将rankMeas化为积 -/
theorem prod14 {x y:L2F L} (h: ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a)*val (y.step b)) :
    rankMeas x y = x.rankMes.prod y.rankMes :=
  mesE _ _ fun a b => by rw [measureReal_prod_prod, rankstep, rankstep, h]
/-- 用积分定义univIci -/
def univIci (x y:L2F L) (a:ℝ):ℝ := ∫ p in univ ×ˢ Ici a, p.1^2 ∂rankMeas x y
/-- 推出0≤univIci x y a -/
theorem univNonneg (x y:L2F L) (a:ℝ):0 ≤ univIci x y a := integral_nonneg fun _ => sq_nonneg _
/-- 改写得univIci x y a≤radius x^2 -/
theorem univLePow (x y:L2F L) (a:ℝ):univIci x y a ≤ radius x^2 := by
  rw [powEqInt, ← mapMes x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memGtMes x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
/-- 将univIci化为积 -/
theorem univEqStep {x y:L2F L} (h: ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a)*val (y.step b))
    (a:ℝ):univIci x y a = val (y.step a)*radius x^2 := by
  have := setIntegral_prod_mul (μ := x.rankMes) (ν := y.rankMes) (fun s:ℝ => s^2) (fun _:ℝ => (1:ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [univIci, prod14 h, this, rankstep, powEqInt, mul_comm]
/-- Flat含Rep及measGt -/
structure Flat (L:Type*) [CRL L] {Ω:Type} [MeasurableSpace Ω] (ν:Measure Ω) where
  Rep:(Ω → ℝ) → L2F L → Prop
  measGt: ∀ {f x}, Rep f x → Measurable f
  memLp: ∀ {f x}, Rep f x → MemLp f 2 ν
  ex: ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add: ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω+g ω) (APF.RMA.box x y)
  smul: ∀ (c:ℝ≥0) {f x}, Rep f x → Rep (fun ω => c*f ω) (c • x)
  lowE: ∀ {f g x y}, Rep f x → Rep g y → cPair x y = ∫ ω, f ω*g ω ∂ν
  law: ∀ {f x}, Rep f x → x.rankMes = ν.map f
/-- 选取函数ν满足Φ.Rep -/
theorem TopConst.isFinGtIndicator {J:Type} [Fintype J] {x x':J → L2F L} (h:TopConst x x') :
    ∃ (ν:Measure (J → ℝ)) (_:IsFiniteMeasure ν) (Φ:Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, subMemL, iso, add, smul, coord, law, -⟩ := h.strictEqUniv
  have zero:subMemL 0 = 0 := by simpa using smul 0 0
  have matEqInner: ∀ f g, cPair (subMemL f) (subMemL g) = ∫ ω, f ω*g ω ∂ν := fun f g => by
    have:cPair (subMemL f) (subMemL g) = inner ℝ g f := by
      rw [cPair, radius, radius, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F:Lp ℝ 2 ν, F =ᵐ[ν] f ∧ subMemL F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F+G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c:ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c:ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (matEqInner F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]
end L2F
end APF
end
end

/- P.M96664 -/
section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.ResGeo.DiracFin
open RMA L2F
variable {L:Type*} [CRL L]
/-- 用数乘定义mes8 -/
def mes8 (c:ℝ):Measure ℝ := (1/2:ℝ≥0∞) • (Measure.dirac c+Measure.dirac (-c))
/-- 将mes8化为商 -/
theorem mesEqIndicator (c:ℝ) (s:Set ℝ):mes8 c s = (s.indicator 1 c+s.indicator 1 (-c))/2 := by
  simp [mes8, ENNReal.div_eq_inv_mul, mul_add]
/-- 验证mes8 c总测度为一 -/
instance (c:ℝ):IsProbabilityMeasure (mes8 c) :=
  ⟨by rw [mesEqIndicator, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩
/-- 分类，把real化为商 -/
theorem mesEqAdd (c a:ℝ) :
    (mes8 c).real (Ici a) = ((if a ≤ c then 1 else 0)+if a ≤ -c then 1 else 0)/2 := by
  rw [Measure.real, mesEqIndicator]
  by_cases h:a ≤ c <;> by_cases h':a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]
/-- 用平移定义mulReal -/
def mulReal (S:L):L2F L := (ofLatEl S).shift (-(1/2))
/-- 核对阶梯值与分段式相等 -/
theorem stepEqBot8 (S:L) (a:ℝ):(mulReal S).step a = if a ≤ -(1/2) then ⊤ else if a ≤ 1/2 then S else ⊥ := by
  rw [mulReal, natAbsEqStep, stepEqBot2]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
/-- 线性组合得LowS (mulReal S) (1/2) -/
theorem lowEqLeft2 (S:L):LowS (mulReal S) (1/2) where
  low a ha := by rw [stepEqBot8, ite_eq_left ha]
  high a ha := by rw [stepEqBot8, ite_eq_right (by linarith), ite_eq_right ha.not_ge]
/-- 环化简，将cPair化为差 -/
theorem mat533 (z:L2F L) (S:L):cPair z (mulReal S) = cPair z (ofLatEl S)-z.mom1/2 := by
  rw [mulReal, matE26]; ring
/-- 改写证环化简验证PairingsAt -/
theorem mat286 {S T U:L} (hS:val (U ⊓ S) = val U/2) (hT:val (U ⊓ T) = val U/2) :
    PairingsAt (mulReal S) (mulReal T) U := by
  rw [PairingsAt, mat533, mat533, mat29, mat29, matIdEq, hS, hT]; ring
variable (hm:totalRank L = 1) {S T:L} (hS:val S = 1/2)
include hm hS
/-- 环化简得(mulReal S).mom1=0 -/
theorem valEqZero746:(mulReal S).mom1 = 0 := by rw [mulReal, natAbsEqAdd, matIdEq, hm, hS]; ring
/-- 以交的值计算配对 -/
theorem matEqSub4 (hT:val T = 1/2):cPair (mulReal S) (mulReal T) = val (S ⊓ T)-1/4 := by
  rw [mat533, valEqZero746 hm hS, matE, mat533, mat29, matIdEq, hT, inf_comm]; ring
/-- 改写得radius (mulReal S)=1/2 -/
theorem sqEqNonnegEq3:radius (mulReal S) = 1/2 := by
  refine (sq_eq_sq₀ (valNN _) (by norm_num)).1 ?_
  rw [← matEqPow, matEqSub4 hm hS hS, inf_idem, hS]; norm_num
/-- 推出IsOpp (mulReal S) (mulReal T) -/
theorem valBot (hT:val T = 1/2) (h:S ⊓ T = ⊥):IsOpp (mulReal S) (mulReal T) :=
  valEqZero68 (by rw [sqEqNonnegEq3 hm hS, sqEqNonnegEq3 hm hT])
    (by rw [matEqSub4 hm hS hT, h, CRL.val_bot, sqEqNonnegEq3 hm hS]; norm_num)
/-- 推出(mulReal S).rankMes=mes8 (1/2) -/
theorem subEqStep:(mulReal S).rankMes = mes8 (1/2) :=
  mesIciEq _ fun a => by
    rw [mesEqAdd, stepEqBot8]
    by_cases h:a ≤ -(1/2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← totalRank, hm]; norm_num
    · by_cases h':a ≤ 1/2 <;> simp only [h, h', ite_true, ite_false, hS, CRL.val_bot] <;> norm_num
omit hm hS
/-- 化简得(c•x).rankMes=mes8 (c*r) -/
theorem mes27 {x:L2F L} {r:ℝ} (hx:x.rankMes = mes8 r) {c:ℝ≥0} (hc:c ≠ 0) :
    (c • x).rankMes = mes8 (c*r) :=
  mesIciEq _ fun a => by
    have pos:(0:ℝ) < c := by positivity
    simp only [stepBd hc, ← rankstep, hx, mesEqAdd, div_le_iff₀' pos, mul_neg]
/-- 推出LowS (APF.RMA.box x y) (R+R') -/
theorem LowS.box {x y:L2F L} {R R':ℝ} (hx:LowS x R) (hy:LowS y R'):LowS (APF.RMA.box x y) (R+R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((APF.RMA.box x y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using stepBd3 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (stepBd5 (z := const (R+R')) (fun b c => ?_) a).trans (constEqBot3 ha).le
    by_cases hb:R < b
    · simp [hx.high b hb]
    by_cases hc:R' < c
    · simp [hy.high c hc]
    rw [constEqTop2 (by linarith)]
    exact le_top
/-- 推出LowS (mapRank f hvAux ht x) R -/
theorem LowS.isoOfDistEq {L':Type*} [CRL L'] (f:L →o L') (hvAux) (ht) {x:L2F L} {R:ℝ} (hx:LowS x R) :
    LowS (mapRank f hvAux ht x) R where
  low a ha := by rw [stepE2, hx.low a ha, ht]
  high a ha := by rw [stepE2, hx.high a ha, bot2 f hvAux]
/-- 将x.rankMes.real化为差 -/
theorem realEqStep3 (x:L2F L) {a b:ℝ} (h:a ≤ b):x.rankMes.real (Ico a b) = val (x.step a)-val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, rankstep, rankstep]
end APF.ResGeo.DiracFin
end
end
