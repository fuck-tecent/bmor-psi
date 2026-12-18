import Conjectures.Goldbach.AlreadRationalRadical.WeightedMeasureComparison
import Conjectures.Goldbach.AlreadRationalRadical.PolynomialHeightEstimates

/-! 在素数阶有限域中构造线性形式，用有限支撑和计数比较所得纤维。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M18949 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace APF.ResGeo
/-- 用积定义eval12 -/
def eval12 (p:ℕ) (c μ:ℝ):ℝ := c*μ/(p:ℝ) ^ ⌊Real.logb p (c*μ)⌋
namespace DisjointLeftFact
variable {p:ℕ} [hp:Fact p.Prime] {c μ:ℝ}
/-- 用p控制1:ℝ -/
theorem pBd:(1:ℝ) < p := by exact_mod_cast hp.out.one_lt
omit hp in
/-- 展开证eval12 p c可测 -/
theorem msEval (c:ℝ):Measurable (eval12 p c) := by
  have h:Measurable fun n:ℤ => (p:ℝ)^n := measurable_from_top
  have h':Measurable fun μ:ℝ => ⌊Real.logb p (c*μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')
/-- 将Real.log化为差 -/
theorem log38 (h:0 < c*μ) :
    Real.log (eval12 p c μ) = Real.log (c*μ) - ⌊Real.logb p (c*μ)⌋ * Real.log p := by
  have := pBd (p := p)
  rw [eval12, Real.log_div h.ne' (by positivity), Real.log_zpow]
/-- 用幂律证eval12属于Set.Ico -/
theorem evalIco (h:0 < c*μ):eval12 p c μ ∈ Set.Ico (1:ℝ) p := by
  have h1 := pBd (p := p)
  have h0:(0:ℝ) < p := by positivity
  have lo:(p:ℝ) ^ ⌊Real.logb p (c*μ)⌋ ≤ c*μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi:c*μ < (p:ℝ)^(⌊Real.logb p (c*μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p:ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩
/-- eval12属于Set.Ico -/
theorem evalIco2 (hc:0 < c) (h:μ ∈ Set.Ico (1:ℝ) p):eval12 p c μ ∈ Set.Ico (1:ℝ) p :=
  evalIco (mul_pos hc (one_pos.trans_le h.1))
/-- 推出IsBddWt p (γ∘eval12 p c) -/
theorem eval72 {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) (hc:0 < c):IsBddWt p (γ ∘ eval12 p c) :=
  ⟨h.1.comp (msEval c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, evalIco2 hc hμ, rfl⟩)⟩
/-- 改写证补集为零 -/
theorem evalEqZero5 {m:Measure ℝ} (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) (hc:0 < c) :
    m.map (eval12 p c) (Set.Ico 1 (p:ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (msEval c) measurableSet_Ico.compl]
  refine measure_mono_null ?_ h
  exact fun _ hμ h' => hμ (evalIco2 hc h')
omit hp in
/-- 证明γ μ*γ' μ:ℝ可积 -/
theorem intgGtReal {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {γ γ':ℝ → ℝ≥0}
    (hγ:IsBddWt p γ) (hγ':IsBddWt p γ'):Integrable (fun μ => (γ μ*γ' μ:ℝ)) m := by
  obtain ⟨measGt, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp measGt).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
end DisjointLeftFact
end APF.ResGeo
end
end

/- P.M70446 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
/-- 对n归纳得ν=volume -/
theorem volume7 {L:ℝ} [Fact (0 < L)] {θ:AddCircle L} (hθ:DenseRange fun n:ℤ => n • θ)
    (ν:Measure (AddCircle L)) [IsFiniteMeasure ν] (h:ν.map (θ + ·) = ν) (h1:ν Set.univ = ENNReal.ofReal L) :
    ν = volume := by
  have comp: ∀ s t:AddCircle L, ν.map (s + ·) = ν → ν.map (t + ·) = ν → ν.map (s+t + ·) = ν :=
    fun s t hs ht => by
      conv_rhs => rw [← hs, ← ht, Measure.map_map (by fun_prop) (by fun_prop)]
      exact congrArg ν.map (funext fun x => add_assoc s t x)
  have neg:ν.map (-θ + ·) = ν := by
    conv_lhs => rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have orbit: ∀ n:ℤ, ν.map (n • θ + ·) = ν := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => simpa only [add_smul, one_smul] using comp _ _ ih h
    | pred n ih => simpa only [sub_eq_add_neg, add_smul, neg_smul, one_smul] using comp _ _ ih neg
  have:ν.IsAddLeftInvariant := ⟨fun t => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    have cont:Continuous fun s:AddCircle L => ∫ x, f (s+x) ∂ν := by
      simpa using continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun s x:AddCircle L => f (s+x)) (by fun_prop) isCompact_univ
    have int: ∀ s:AddCircle L, ∫ x, f x ∂ν.map (s + ·) = ∫ x, f (s+x) ∂ν := fun s =>
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable
    rw [int]
    exact hθ.induction_on t (isClosed_eq cont continuous_const) fun n => by rw [← int, orbit]⟩
  have e := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  rw [e, smul_apply, AddCircle.measure_univ, ENNReal.smul_def, smul_eq_mul] at h1
  rw [e, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right (by simpa using Fact.out) ENNReal.ofReal_ne_top).1 h1),
    one_smul]
variable {p:ℕ} [hp:Fact p.Prime]
/-- 为0<Real.log p给出Fact -/
instance instLog:Fact (0 < Real.log p) := ⟨Real.log_pos pBd⟩
/-- 取addLog为Real.log μ:ℝ -/
def addLog (p:ℕ) (μ:ℝ):AddCircle (Real.log p) := (Real.log μ:ℝ)
/-- 用指数定义expCircle -/
def expCircle (p:ℕ) [Fact p.Prime] (x:AddCircle (Real.log p)):ℝ :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)
omit hp in
/-- 素幂滤过中addLog p可测 -/
theorem ms19:Measurable (addLog p) := AddCircle.measurable_mk'.comp Real.measurable_log
/-- 素幂滤过中expCircle p可测 -/
theorem ms21:Measurable (expCircle p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ 0).measurable)
omit hp in
/-- 对数属于对数 -/
theorem logIco {μ:ℝ} (h:μ ∈ Set.Ico (1:ℝ) p):Real.log μ ∈ Set.Ico 0 (0+Real.log p) :=
  ⟨Real.log_nonneg h.1, by rw [zero_add]; exact Real.log_lt_log (one_pos.trans_le h.1) h.2⟩
/-- 推出expCircle p (addLog p μ)=μ -/
theorem expCircleEq {μ:ℝ} (h:μ ∈ Set.Ico (1:ℝ) p):expCircle p (addLog p μ) = μ :=
  (congrArg Real.exp (AddCircle.equivIco_coe_of_mem (logIco h))).trans (Real.exp_log (one_pos.trans_le h.1))
/-- 把映射化为m -/
theorem mE20 {m:Measure ℝ} (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0):(m.map (addLog p)).map (expCircle p) = m := by
  rw [Measure.map_map ms21 ms19]
  exact (Measure.map_congr (Filter.mem_of_superset h fun _ => expCircleEq)).trans Measure.map_id
/-- 将addLog化为和 -/
theorem evalEqAdd4 {c μ:ℝ} (hc:0 < c) (h:0 < μ):addLog p (eval12 p c μ) = addLog p c+addLog p μ := by
  rw [addLog, addLog, addLog, log38 (mul_pos hc h), Real.log_mul hc.ne' h.ne', AddCircle.coe_sub, AddCircle.coe_add,
    ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
/-- 用外延性，把映射化为限制 -/
theorem mesEqVolume:(logMes p).map Real.log = volume.restrict (Set.Ico 0 (0+Real.log p)) := by
  ext A hA
  have hB:MeasurableSet (Real.log ⁻¹' A ∩ Set.Ico (1:ℝ) p) :=
    (Real.measurable_log hA).inter measurableSet_Ico
  have pos: ∀ μ ∈ Real.log ⁻¹' A ∩ Set.Ico (1:ℝ) p, 0 < μ := fun μ h => one_pos.trans_le h.2.1
  have evalNe:Real.log '' (Real.log ⁻¹' A ∩ Set.Ico (1:ℝ) p) = A ∩ Set.Ico 0 (0+Real.log p) := by
    refine Set.Subset.antisymm (by rintro _ ⟨μ, h, rfl⟩; exact ⟨h.1, logIco h.2⟩) fun t ht => ?_
    refine ⟨Real.exp t, ⟨by simpa using ht.1, Real.one_le_exp ht.2.1, ?_⟩, Real.log_exp t⟩
    rw [← Real.lt_log_iff_exp_lt (one_pos.trans pBd), ← zero_add (Real.log p)]
    exact ht.2.2
  have := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun μ h => (Real.hasDerivAt_log (pos μ h).ne').hasDerivWithinAt) (Real.log_injOn_pos.mono (fun {_} h => pos _ h)) 1
  rw [evalNe] at this
  rw [Measure.map_apply Real.measurable_log hA, logMes, withDensity_apply _ (Real.measurable_log hA),
    Measure.restrict_restrict (Real.measurable_log hA), Measure.restrict_apply hA, ← setLIntegral_one, ← Pi.one_def,
    this]
  refine setLIntegral_congr_fun hB fun μ h => ?_
  simp [abs_of_pos (pos μ h)]
/-- 按定义，把映射化为volume -/
theorem mesEqVolume2:(logMes p).map (addLog p) = volume := by
  rw [← (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← mesEqVolume, Measure.map_map AddCircle.measurable_mk' Real.measurable_log]
  rfl
omit hp in
/-- 化简证补集为零 -/
theorem mesEqZero:logMes p (Set.Ico 1 (p:ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply measurableSet_Ico.compl]; simp)
/-- 构造DenseRange所需见证 -/
theorem dnsRangeGt (h3:3 ≤ p):DenseRange fun n:ℤ => n • addLog p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 ((AddCircle.coe_nsmul ..).trans h)
  have hMatEval:0 < Real.log p := Fact.out
  have existsAdjoinRange_2:0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.log_sqrt zero_le_two, zsmul_eq_mul, nsmul_eq_mul] at hk
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := k) (by
    have:(0:ℝ) ≤ k*Real.log p := hk ▸ by positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this hMatEval)
  have e:((p^(2*k):ℕ):ℝ) = ((2^n:ℕ):ℝ) := by
    refine Real.log_injOn_pos (by simp [hp.out.pos]) (by simp) ?_
    push_cast at hk ⊢
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have dvd:2 ∣ p^(2*k) := Nat.cast_injective e ▸ dvd_pow_self 2 hn.ne'
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 (Nat.prime_two.dvd_of_dvd_pow dvd)
  omega
/-- 由同余性得m=logMes p -/
theorem mEqMes2 (h3:3 ≤ p) (m:Measure ℝ) [IsFiniteMeasure m] (h0:m (Set.Ico 1 (p:ℝ))ᶜ = 0)
    (h1:m.real Set.univ = Real.log p) (h:m.map (eval12 p √2) = m):m = logMes p := by
  rw [← mE20 h0, ← mE20 (mesEqZero (p := p)), mesEqVolume2]
  refine congrArg _ (volume7 (dnsRangeGt h3) _ ?_ ?_)
  · conv_rhs => rw [← h]
    rw [Measure.map_map (by fun_prop) ms19, Measure.map_map ms19 (msEval _)]
    refine Measure.map_congr (Filter.mem_of_superset h0 fun μ hμ => ?_)
    exact (evalEqAdd4 (by positivity) (one_pos.trans_le hμ.1)).symm
  · rw [Measure.map_apply ms19 .univ, Set.preimage_univ, ← h1, ofReal_measureReal]
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M12747 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
open RMA PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M} {L:Type}
/-- 由同余性证ZMod线性无关 -/
theorem liZMod3 {i j:ℕ} (h:i ≠ j):LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (coordFn p i) hst, by simpa [h.symm] using congrArg (coordFn p j) hst⟩
/-- 构造Y.IsBalancedAt所需见证 -/
theorem gen6 {X Y:PHM a} (h:Compatible X Y) (i j:ℕ):Y.IsBalancedAt i (X.f j) ∧ Y.IsBalancedAt i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.impTopSmulEq (evMono i) (by simp) (valNeZero3 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.impTopLeftNeZeroSmul (evMono i) (by simp) (evMono i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.impTopSmulEq (evMono i) (by simp) (valNeZero3 j) (.inl (by simp [ne])),
      h.impTopLeftNeZeroSmul (evMono i) (by simp) (evMono j) (.inl (by simp [ne.symm]))⟩
section Block
variable [Fintype L] {t:L → ℕ ↪ ℕ} (ht:OrderDualH t) {δ:evGL p →* evGL p} (hδ:ZRange t Finset.univ δ)
include ht hδ
/-- 由同余性验证IsPtModel -/
theorem memIffGt (X:PHM a) (l:L) :
    IsPtModel (a.comp δ) (fun d => X.F (zMod14 (t l) d)) fun φ => X.H (finsuppDom (t l) φ) :=
  { zModGt40 X (t l) with
    smul_F g d hd := by rw [Action.subAppEq, X.smul_F _ _ (zNeZero5 hd), (hδ g).1 l (Finset.mem_univ l)]
    smul_H g φ hφ := (X.smul_H _ _ (hφ.finsuppDom _)).trans (congrArg X.H (hδ.toLinOnePt ht g l φ)) }
/-- 用toModel定义elimEqMat -/
def elimEqMat (X:PHM a) (l:L):PHM (a.comp δ) := (memIffGt ht hδ X l).toModel
/-- 把f化为X.f (t l i) -/
theorem coeffGenEq (X:PHM a) (l:L) (i:ℕ):(elimEqMat ht hδ X l).f i = X.f (t l i) := coeff10 X (t l) i
/-- 把h化为X.h (t l i) -/
theorem genEq (X:PHM a) (l:L) (i:ℕ):(elimEqMat ht hδ X l).h i = X.h (t l i) := rkBd2 X (t l) i
/-- 化简传递Compatible条件 -/
theorem genEqGen {X Y:PHM a} (h:Compatible X Y) (l l':L):Compatible (elimEqMat ht hδ X l) (elimEqMat ht hδ Y l') := by
  simp only [Compatible, IsBalancedAt, coeffGenEq, genEq]
  exact ⟨(gen6 h _ _).1, (gen6 h _ _).2, (gen6 h _ _).1, (gen6 h _ _).2⟩
/-- 按定义求pairing的值 -/
theorem disjointLeftBlockEq [DecidableEq L] {X Y:PHM a} (h:Compatible X Y) (l l':L) :
    pairing (elimEqMat ht hδ X l) (elimEqMat ht hδ Y l') = if l = l' then pairing X Y else 0 := by
  rw [pairing, coeffGenEq, coeffGenEq]
  split_ifs with e
  · exact e ▸ h.matEqInt (valNeZero3 _)
  · exact h.matEqZero26 (liZMod3 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block
section Products
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {m:Measure ℝ} [IsFiniteMeasure m]
  (supp:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {f:BddWt (p := p) → X}
  (hf: ∀ γ γ', cPair (f γ) (f γ') = ∫ μ, (γ.1 μ*γ'.1 μ:ℝ) ∂m)
include supp hf
omit [Fact (Nat.Prime p)] in
/-- 环化简，把f bs2化为APF.RMA.box -/
theorem matAddEq {γ γ' bs2:BddWt} (h: ∀ μ, bs2.1 μ = γ.1 μ+γ'.1 μ):f bs2 = (APF.RMA.box (f γ) (f γ')) := by
  have add: ∀ η, cPair (f η) (f bs2) = cPair (f η) (f γ)+cPair (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (intgGtReal supp η.2 γ.2) (intgGtReal supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq:radius (APF.RMA.box (f γ) (f γ'))^2 = radius (f bs2)^2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow, ← matEqPow, add, matE (f bs2), matE (f bs2), add, add,
      matE (f γ') (f γ)]
    ring
  exact wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (by rw [sq, ← matEqPow, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
/-- 化简证环化简得f γ'=c•f γ -/
theorem matMulEq {c:ℝ≥0} {γ γ':BddWt} (h: ∀ μ, γ'.1 μ = c*γ.1 μ):f γ' = c • f γ := by
  have mul: ∀ η, cPair (f η) (f γ') = c*cPair (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [intIoi, ← matEqPow, ← matEqPow, mat9, matE2, mul, matE (f γ'), mul]
  ring
end Products
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- 定义mesFin -/
def mesFin (P:BddWt (p := p) → PHM a) (m:Measure ℝ) [fin:IsFiniteMeasure m]
    (supp:m (Set.Ico 1 (p:ℝ))ᶜ = 0) (hc: ∀ γ γ', Compatible (P γ) (P γ'))
    (hip: ∀ γ γ', pairing (P γ) (P γ') = ∫ μ, (γ.1 μ*γ'.1 μ:ℝ) ∂m)
    (placeA: ∀ (I:Set ℝ) (γ:BddWt), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsStarExtremal) :
    SpectralRep (P (.const 1)) :=
  have hMat9 := fun γ γ' => ((hc γ γ').matEqInt3 (evMono 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, ofWt := P, pairing_ofWeight_eq_integral := hip, one := ⟨rfl, rfl⟩, isStarExtremal_indicator := placeA
    add γ γ' _ h := ⟨hc γ γ', matAddEq supp hip h, matAddEq supp hMat9 h⟩
    smul _ _ _ h := ⟨matMulEq hip h, matMulEq hMat9 h⟩ }
variable [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 归纳证使Z.F d与foldr相等 -/
private theorem exFoldrBox (hM:M.mass = 1) (X₀:PHM a) (Y:L → PHM a) (hc: ∀ i j, Compatible (Y i) (Y j))
    {s:List L} (hs:s.Nodup): ∃ Z:PHM a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr APF.RMA.box 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr APF.RMA.box 0) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = (s.map fun i => pairing (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  induction s with
  | nil =>
    refine ⟨(0:ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [pairing, PHM.f]⟩, fun _ _ => mulZeroNonnegGe hM X₀⟩
    have:V.IsBalancedAt 0 0 := (V.antipodal.sEqStep 0).2 (by simp)
    simp only [Compatible, nullEq, smulEqEq, RMA.valEqZero3, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨mat81, hMat43⟩ := hV (Y i) fun j => hc j i
    have sum := boxCondBox mat81.symm
    refine ⟨(Y i).box Z mat81.symm, fun d => congrArg (APF.RMA.box ((Y i).F d)) (hF d), fun φ => congrArg (APF.RMA.box ((Y i).H φ)) (hH φ),
      fun V h => ⟨sum.topBoxH (h i) (hV V h).1, ?_⟩, fun suppE placeA => IsStarExtremal.mprA hM sum ?_ (placeA i) (hU suppE placeA)⟩
    · rw [sum.tendstoGtTop4 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [pairing, matE]
      refine hMat43.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact suppE j i fun e => hi (e ▸ hj)
omit [IsAlgClosed K] in
/-- 化简证使Z.F d与boxSum相等 -/
theorem exSpanUniv [Fintype L] (hM:M.mass = 1) (X₀:PHM a) (Y:L → PHM a)
    (hc: ∀ i j, Compatible (Y i) (Y j)): ∃ Z:PHM a, (∀ d, Z.F d = boxSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = boxSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compatible (Y i) V) → Compatible Z V ∧ pairing Z V = ∑ i, pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → pairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsStarExtremal) → Z.IsStarExtremal) := by
  simpa only [Finset.sum_map_toList, boxSum] using exFoldrBox hM X₀ Y hc (Finset.nodup_toList Finset.univ)
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M53678 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
open RMA PHM
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {L:Type}
/-- 对s归纳证mapF与boxSum换序 -/
theorem span16 {K:Type} [Field K] {M N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS) (h) (s:Finset L) (u:L → M.F) :
    FMS.mapF φ h (boxSum s u) = boxSum s fun l => FMS.mapF φ h (u l) := by
  unfold boxSum
  induction s.toList with
  | nil => exact coneEqZero φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, coneE, ih, List.map_cons, List.foldr_cons]
/-- 把B.F γ d化为FMS.mapF -/
theorem diteEqLeftEq7 (B:WtModel p M) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) (d:FpSpace p) :
    B.F γ d = FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt ⟨γ, hγ⟩).F d) := dite_eq_left hγ
/-- 把B.H γ φ化为FMS.mapF -/
theorem diteEqLeftEq5 (B:WtModel p M) {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ) (φ:FpDual p) :
    B.H γ φ = FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
/-- 改写证使B'.H γ φ与B.H相等 -/
theorem sgEqApp (B:WtModel p M) (ι:ℕ ↪ ℕ): ∃ B':WtModel p M, ∀ γ, IsBddWt p γ →
    (∀ d, B'.F γ d = B.F γ (zMod14 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (finsuppDom ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.rkBd B.mass ι, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [diteEqLeftEq7 _ hγ, diteEqLeftEq7 _ hγ]
    exact congrArg (fun X:PHM _ => FMS.mapF B.φ _ (X.F d)) (B.B.rkBdId3 B.mass ι ⟨γ, hγ⟩)
  · rw [diteEqLeftEq5 _ hγ, diteEqLeftEq5 _ hγ]
    exact congrArg (fun X:PHM _ => FMS.mapF B.φ _ (X.H φ)) (B.B.rkBdId3 B.mass ι ⟨γ, hγ⟩)
/-- 组合BddWt数据得到toFunInvFun -/
def toFunInvFun {c:ℝ≥0} (hc:0 < c) (γ:BddWt (p := p)):BddWt (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ eval12 p c), (eval72 (p := p) γ.2 hc).smul _⟩
/-- 分类核对toFunInvFun条件 -/
theorem indicatorToNNReal_4 {c:ℝ≥0} (hc:0 < c) {I:Set ℝ} {γ:BddWt (p := p)}
    (h: ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ:ℝ} (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    (toFunInvFun hc γ).1 μ = 0 ∨ ∃ n:ℤ, (toFunInvFun hc γ).1 μ = μ*(p:ℝ)^n := by
  have e:(toFunInvFun hc γ).1 μ = c⁻¹*I.indicator Real.toNNReal (eval12 p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI:eval12 p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c*μ)⌋, ?_⟩
    have:(c:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (evalIco2 (NNReal.coe_pos.2 hc) hμ).1), eval12, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])
/-- 环化简，把积分化为积 -/
theorem mesEval {c:ℝ≥0} (hc:0 < c) (γ γ':BddWt (p := p)) (m:Measure ℝ) (n:ℝ≥0) :
    ∫ μ, (γ.1 μ*γ'.1 μ:ℝ) ∂(n*c⁻¹^2) • m.map (eval12 p c) =
      n * ∫ μ, ((toFunInvFun hc γ).1 μ*(toFunInvFun hc γ').1 μ:ℝ) ∂m := by
  have measGt:Measurable fun μ => (γ.1 μ*γ'.1 μ:ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (msEval _).aemeasurable measGt.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [toFunInvFun, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring
/-- 选取B满足NZFS -/
theorem span40 (B:WtModel p M) [Fintype L] [Nonempty L] {t:L → ℕ ↪ ℕ} (ht:OrderDualH t) {c:ℝ≥0}
    (hc:0 < c) :
    ∃ B':WtModel p M, ∀ γ, IsBddWt p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • boxSum Finset.univ fun l => B.F (γ ∘ eval12 p c) (zMod14 (t l) d)) ∧
      ∀ φ, NZFS p φ → B'.H γ φ = c⁻¹ • boxSum Finset.univ fun l => B.H (γ ∘ eval12 p c) (finsuppDom (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := tendstoBd2 (p := p) ht Finset.univ
  let Y:BddWt → L → PHM (B.a.comp δ) := fun γ => elimEqMat ht hδ (B.B.ofWt (toFunInvFun hc γ))
  have compat: ∀ γ γ' l l', Compatible (Y γ l) (Y γ' l') := fun γ γ' => genEqGen ht hδ (B.B.topBoxH _ _)
  have prod: ∀ γ γ' l l', pairing (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((toFunInvFun hc γ).1 μ*(toFunInvFun hc γ').1 μ:ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [disjointLeftBlockEq ht hδ (B.B.topBoxH _ _), B.B.pairing_ofWeight_eq_integral]
  choose Z hF hH hV hU using fun γ => exSpanUniv B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have mulReal: ∀ γ γ' l, Compatible (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := mesFin Z (((Fintype.card L:ℝ≥0)*c⁻¹^2) • B.B.m.map (eval12 p c))
    (by rw [smul_apply, evalEqZero5 B.B.supp (NNReal.coe_pos.2 hc), smul_zero])
    (fun γ γ' => (hV γ _ (mulReal γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.rank_app⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [diteEqLeftEq7 _ hγ, span3]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((span16 _ _ _ _).trans (spanE fun l _ => ?_))
      exact (diteEqLeftEq7 B (toFunInvFun hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulEq (eval72 hγ hc) _ (zNeZero5 hd))
    · rw [diteEqLeftEq5 _ hγ, span3]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((span16 _ _ _ _).trans (spanE fun l _ => ?_))
      exact (diteEqLeftEq5 B (toFunInvFun hc ⟨γ, hγ⟩).2 _).symm.trans (B.smulTopEq (eval72 hγ hc) _ (hφ.finsuppDom _))
  · have one: ∀ l, pairing (Y γ l) (Z γ') = ∫ μ, ((toFunInvFun hc γ).1 μ*(toFunInvFun hc γ').1 μ:ℝ) ∂B.B.m := fun l => by
      rw [pairing, matE]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (mulReal γ γ')).2, mesEval hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.limIcc B.mass _ fun μ => indicatorToNNReal_4 hc hγ).rkBd B.mass (t l)
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M90316 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {C:Finset (OnePoint (ZMod p))}
  {z z':OnePoint (ZMod p) → M.F}
/-- 将invFun值化为v -/
private theorem invFun4 (v:OnePoint (ZMod p)):Function.invFun (ptEmb (K := PFC p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
/-- 推出P (Function.invFun (ptEmb p) w) -/
theorem sfInvFunMem {P:OnePoint (ZMod p) → Prop} (h: ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (ptEmb (K := PFC p) p), P (Function.invFun (ptEmb p) w) := fun w hw => by
  obtain ⟨v, hvAux, rfl⟩ := Finset.mem_map.1 hw
  rw [invFun4]
  exact h v hvAux
/-- z换成z'不改变fibZMod -/
theorem memInvFunEq (h: ∀ v ∈ C, z v = z' v) (s):fibZMod p C z s = fibZMod p C z' s := rangeOnePtEq p _ _ _ _ (sfInvFunMem h)
/-- 用cPair控制和式 -/
theorem sumBd10 (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) (s) (u:M.F) :
    ∑ v ∈ C, cPair (z v) u ≤ cPair (fibZMod p C z s) u := by
  simpa only [fibZMod, Finset.sum_map, invFun4] using
    matBd6 p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) u
/-- 双向比较得fibZMod p ∅ z s=0 -/
theorem emptyEqZero2 (z:OnePoint (ZMod p) → M.F) (s):fibZMod p ∅ z s = 0 :=
  iffEqZeroDist.1 (le_antisymm (sumBd5 p _ _ _) (valNN _))
/-- 化简得fibZMod p C z s=z a -/
theorem invMapEq {a:OnePoint (ZMod p)} (ha:a ∈ C) (h0: ∀ v ∈ C, v ≠ a → z v = 0) (s):fibZMod p C z s = z a := by
  rw [fibZMod, offRangeEq p _ _ (N := {ptEmb p a}) (by simpa using ha), rangeInjOfEq, invFun4]
  intro w hw hNeA
  obtain ⟨v, hvAux, rfl⟩ := Finset.mem_map.1 hw
  rw [invFun4]
  exact h0 v hvAux fun e => hNeA (by simp [e])
variable {n n':M.F} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ C, L2F.stepCan n n' (z v))
include hn hk
/-- 验证素幂滤过的L2F.stepCan -/
theorem cardCard (s):L2F.stepCan n n' (fibZMod p C z s) := oneLab p _ _ _ hn (sfInvFunMem hk)
/-- 化简证fibZMod与box换序 -/
theorem card13 (c:ℝ≥0) (s):fibZMod p C (fun v => (APF.RMA.box (z v) (c • n))) s = (APF.RMA.box (fibZMod p C z s) (((C.card:ℝ≥0)*c) • n)) := by
  simpa only [fibZMod, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum6 p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) hn (sfInvFunMem hk) fun _ => c
/-- 把配对展开为求和 -/
theorem mat174 (s):cPair n (fibZMod p C z s) = ∑ v ∈ C, cPair n (z v) := by
  have h₁ := sumBd10 C z s n
  have h₂ := sumBd10 C z s n'
  have h₃ := (hn.sEqStep _).1 (cardCard hn hk s)
  have h₄: ∑ v ∈ C, cPair (z v) n + ∑ v ∈ C, cPair (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvAux => (hn.sEqStep _).1 (hk v hvAux)
  simp only [matE n]
  linarith
end APF.ResGeo
end
end

/- P.M25964 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {p:ℕ} [Fact p.Prime]
/-- 用memInvFunEq推出radius -/
theorem cardA25 {M:FMS.{0} (PFC p)} {Ξ hyA2:M.F} (powerSeriesCoeff_13:L2F.IsOpp Ξ hyA2) (C:Finset (OnePoint (ZMod p)))
    {x y:OnePoint (ZMod p) → M.F} (hy: ∀ v ∈ C, L2F.stepCan Ξ hyA2 (y v)) (h: ∀ v ∈ C, IsAsymptotic Ξ (x v) (y v)) (s) :
    radius (fibZMod p C x s) ≤ radius (fibZMod p C y s) ∧
      (radius (fibZMod p C y s) ≤ radius (fibZMod p C x s) → 3 ≤ C.card → s ∉ C → IsAsymptotic Ξ (fibZMod p C x s) (fibZMod p C y s)) := by
  obtain ⟨N, d, V', grA, bot⟩ := exSubfldOnePt Ξ
  have statement_eq_proof_type:fibZMod p C (fun v => d.mapF (x v)) s = d.mapF (fibZMod p C y s) := by
    rw [bot C y s (mat174 powerSeriesCoeff_13 hy s).le]
    exact memInvFunEq (fun v hvAux => dist_eq_zero.1 ((dist28 grA _ _).symm.trans (h v hvAux))) s
  have matIdEq2:radius (fibZMod p C (fun v => d.mapF (x v)) s) = radius (fibZMod p C y s) := by
    rw [statement_eq_proof_type]
    exact (L2F.mat18 (d.app Unit) (d.rank_app Unit) (d.app_top Unit) (fibZMod p C y s) 0).2
  let x':OnePoint (PFC p) → M.F := fun v => x (Function.invFun (ptEmb p) v)
  refine ⟨(smulContLe p (C.map (ptEmb p)) x' (ptEmb p s) d (ptEmb p s)).trans matIdEq2.le, fun le h3 hs => ?_⟩
  rw [IsAsymptotic, dist28 grA, ← statement_eq_proof_type, dist_eq_zero]
  exact distLeAntisymmGt p (C.map (ptEmb p)) x' d (s := ptEmb p s) (by simpa using h3) (by simpa using hs) (matIdEq2.trans_le le)
end APF.ResGeo
end
end

/- P.M47848 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SupportedEqSingle
open RMA CAT0 FMS
section Action
variable {K:Type} [Field K] {N:FMS.{0} K} {Γ T:Type}
/-- 用上确界定义sub85 -/
def sub85 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (x:ι → N.F) (α:ι → ℝ):N.Sub κ :=
  ⨆ i, SMS.Sub.colImage (fun k => t k i) ((x i).step (α i))
/-- 把φ.app化为sub85 -/
theorem appMat2 {N':FMS.{0} K} (φ:N.toSMS.Hom N'.toSMS)
    (h: ∀ A:N.Sub Unit, rank (M := N') (φ.app Unit A) = rank A) {ι κ:Type} [Fintype ι] [Fintype κ]
    (t:Matrix κ ι K) (x:ι → N.F) (α:ι → ℝ) :
    φ.app κ (sub85 t x α) = sub85 t (fun i => mapF φ h (x i)) α := by
  simp only [sub85, app14, φ.app6, coneEqApp]
/-- 将rank化为秩 -/
def Mat17 (x:T → N.F) (σ:Γ → T → T):Prop :=
  ∀ (g:Γ) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (a:ι → T) (α:ι → ℝ),
    rank (sub85 t (fun i => x (σ g (a i))) α) = rank (sub85 t (fun i => x (a i)) α)
/-- 化简证使ψ.app与阶梯值相等 -/
theorem appEqStep2 {x:T → N.F} {σ:Γ → T → T} (inv:Mat17 x σ) {o:T} (ho:x o = 0)
    (hσ: ∀ g, x (σ g o) = 0)
    (gen: ∀ (ι:Type) [Fintype ι], N.genCl (Set.range fun q:T × ℝ => (x q.1).step q.2) ι = Set.univ) (g:Γ) :
    ∃ ψ:N.toSMS.Hom N.toSMS, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι:Type) [Fintype ι] (A:N.Sub ι), rank (M := N) (ψ.app ι A) = rank A := by
  let r:Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range:(Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q:T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q:T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := toRingEqMap N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, L2F.stepEqBot]) (by simp [r, hσ, L2F.stepEqBot]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩
/-- 逐点证使M₀.mass与N.mass相等 -/
theorem exSub5 [Group Γ] {x:T → N.F} {σ:Γ → T → T} (one: ∀ τ, σ 1 τ = τ)
    (mul: ∀ g h τ, σ (g*h) τ = σ g (σ h τ)) (inv:Mat17 x σ) {o:T} (ho: ∀ g, x (σ g o) = 0) :
    ∃ (M₀:FMS.{0} K) (φ:M₀.toSMS.Hom N.toSMS)
      (hφ: ∀ (ι:Type) [Fintype ι] (S:M₀.Sub ι), rank (M := N) (φ.app ι S) = rank S) (a:Action Γ M₀) (x₀:T → M₀.F),
      M₀.mass = N.mass ∧ (∀ τ, mapF φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.smul g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰:Set (N.Sub Unit) := Set.range fun q:T × ℝ => (x q.1).step q.2
  have hφ := fun (ι:Type) [Fintype ι] => N.genApp 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => coneEqY (N.gen3 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.rangeIff4 𝒰).2 (N.aMem11 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen: ∀ (ι:Type) [Fintype ι],
      (N.gen 𝒰).genCl (Set.range fun q:T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => genEqUniv <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← coneEqApp _ (hφ Unit), hx₀]⟩
  have inv₀:Mat17 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, appMat2 _ (hφ Unit), appMat2 _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero: ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isoCone _ (hφ Unit)).injective (by rw [hx₀, ho, FMS.coneEqZero])
  choose ψ hψ hlg using appEqStep2 inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.gen3 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => L2F.ext (funext (hψ g τ))⟩
  · refine appSub3 (ψ 1) (ψ := .idA _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, SMS.Hom.appEqA]
  · refine appSub3 (ψ (g*h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [SMS.Hom.app10, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [SMS.Hom.app10, hψ, hψ, hψ, mul]
end Action
variable {p:ℕ} [Fact p.Prime]
/-- 由FpSpace构造Tag -/
abbrev Tag (p:ℕ) [Fact p.Prime]:Type := FpSpace p ⊕ {φ:FpDual p // NZFS p φ}
/-- 用外延性传递NZFS条件 -/
theorem toLinMapA (g:evGL p) {φ:FpDual p} (h:NZFS p φ):NZFS p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
/-- 化简得NZFS p (c•φ)↔NZFS p φ -/
theorem iffNeEqEqZero {c:ZMod p} (hc:c ≠ 0) {φ:FpDual p}:NZFS p (c • φ) ↔ NZFS p φ := by
  simp only [NZFS, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
/-- 由单调性得NZFS p (coordFn p i) -/
theorem evMono (i:ℕ):NZFS p (coordFn p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [coordFn, e] using LinearMap.congr_fun h (e p i)
  · simp [coordFn, e, hn.ne]
/-- 构造NZFS所需见证 -/
theorem addZMod:NZFS p (coordFn p 0+coordFn p 1) := by
  refine ⟨fun h => ?_, ((evMono (p := p) 0).2.and (evMono (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [coordFn, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]
/-- 逐分支定义move -/
def Tag.move (g:evGL p):Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, toLinMapA g φ.2⟩
/-- 要求SFTag含inv及smulEq -/
structure SFTag {N:FMS.{0} (PFC p)} (F:FpSpace p → N.F) (H:FpDual p → N.F):Prop where
  valEqZero25:F 0 = 0
  inv:Mat17 (Sum.elim F fun φ => H φ.1) Tag.move
  smulEq: ∀ (c:ZMod p) d, c ≠ 0 → F (c • d) = F d
  smulTopEq: ∀ (c:ZMod p) φ, c ≠ 0 → NZFS p φ → H (c • φ) = H φ
  mean:(F (e p 0)).mom1 = 0
  topA:L2F.IsOpp (F (e p 0)) (H (coordFn p 0))
  hMatEqZero:cPair (F (e p 0)) (F (e p 1)) = 0
  hMatEqZero3:cPair (F (e p 0)) (H (coordFn p 1)) = 0
  hMatEqZero2:cPair (H (coordFn p 0)) (H (coordFn p 1)) = 0
  add9:(APF.RMA.box (F (e p 0+e p 1)) (F (e p 1))) = (APF.RMA.box (F (e p 0)) (F (e p 1)))
  hFinsuppLapply:(APF.RMA.box (H (coordFn p 0+coordFn p 1)) (H (coordFn p 1))) = (APF.RMA.box (H (coordFn p 0)) (H (coordFn p 1)))
open Classical in
/-- 分类证使Z.H 1 φ与H φ相等 -/
theorem SFTag.msEqIoc {N:FMS.{0} (PFC p)} (hN:N.mass = 1) {F:FpSpace p → N.F} {H:FpDual p → N.F}
    (h:SFTag F H): ∃ Z:WtModel p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, NZFS p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := exSub5 (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.valEqZero25
  let H₀:FpDual p → M₀.F := fun φ => if hφ:NZFS p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have hInr62: ∀ {φ} (hφ:NZFS p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF: ∀ d, mapF ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH: ∀ {φ}, NZFS p φ → mapF ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [hInr62 hφ, hx]; rfl
  have inj := (isoCone ι (hι Unit)).injective
  have e₀ := evMono (p := p) 0
  have e₁ := evMono (p := p) 1
  let X:PHM a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      smul_F := fun g d _ => move g _
      smul_H := fun g φ hφ => by rw [hInr62 hφ, hInr62 (toLinMapA g hφ), move]; rfl
      F_smul := fun c d hc => inj (by rw [hF, hF, h.smulEq c d hc])
      H_smul := fun c φ hc => by
        by_cases hφ:NZFS p φ
        · exact inj (by rw [hH hφ, hH ((iffNeEqEqZero hc).2 hφ), h.smulTopEq c φ hc hφ])
        · simp only [H₀, iffNeEqEqZero hc, hφ, dite_false]
      mean := by rw [← FMS.coneE5 ι (hι Unit), hF, h.mean]
      antipodal := by rw [← coneIff ι (hι Unit), hF, hH e₀]; exact h.topA
      pairFF0 := by rw [← FMS.mat20 ι (hι Unit), hF, hF, h.hMatEqZero]
      conePairing_F_H_eq_zero := by rw [← FMS.mat20 ι (hι Unit), hF, hH e₁, h.hMatEqZero3]
      conePairing_H_H_eq_zero := by rw [← FMS.mat20 ι (hι Unit), hH e₀, hH e₁, h.hMatEqZero2]
      box_F_add_self_left := inj (by simp only [FMS.coneE, hF, h.add9])
      box_H_add_self_left := inj (by simp only [FMS.coneE, hH e₀, hH e₁, hH addZMod, h.hFinsuppLapply]) }
  obtain ⟨B⟩ := APF.ResGeo.msEqIoc (mass.trans hN) X
  let Z:WtModel p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.allE hd).trans (hF d), fun φ hφ => (Z.range17 hφ).trans (hH hφ)⟩
end APF.ResGeo.SupportedEqSingle
end
end

/- P.M83340 -/
section
open scoped BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
/-- 对K归纳证a*ρ^K-a的上下界 -/
theorem rangeBd27 {a ρ:ℝ} (ha:0 ≤ a) (hρ:0 < ρ) (K:ℕ) :
    ∑ k ∈ Finset.range K, a*ρ^k*Real.log ρ ≤ a*ρ^K-a ∧
      a*ρ^K-a ≤ ρ * ∑ k ∈ Finset.range K, a*ρ^k*Real.log ρ := by
  have low:Real.log ρ ≤ ρ-1 := Real.log_le_sub_one_of_pos hρ
  have high:ρ-1 ≤ ρ*Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos:0 ≤ a*ρ^K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]
/-- 取mat3为(1+η/2)/(1-η/4) -/
def mat3 (η:ℝ):ℝ := (1+η/2)/(1-η/4)
/-- 用下取整定义countA -/
def countA (θ η:ℝ):ℕ := ⌊Real.log θ⁻¹/ResGeo.winMass η⌋₊
/-- 用积定义valLtOne4 -/
def valLtOne4 (θ η L:ℝ) (k:ℕ):ℝ := θ*L*mat3 η^k/(1-η/4)
/-- 用像定义cardLI -/
def cardLI (θ η L:ℝ):Finset ℝ := (Finset.range (countA θ η)).image (valLtOne4 θ η L)
variable {θ η L:ℝ}
/-- 由le_trans推得oneLtMat -/
theorem oneLtMat (hη:0 < η) (existsCongr:η < 1/4):1 < mat3 η ∧ mat3 η ≤ 1+η ∧ η/2 ≤ ResGeo.winMass η := by
  have pos:0 < 1-η/4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith
/-- 将lo值化为θ*L*mat3 η^k -/
theorem matIdL (existsCongr:η < 1/4) (k:ℕ):ResGeo.lo η (valLtOne4 θ η L k) = θ*L*mat3 η^k :=
  div_mul_cancel₀ _ (by linarith)
/-- 环化简，将ResGeo.hiEnd化为积 -/
theorem matId2L (k:ℕ):ResGeo.hiEnd η (valLtOne4 θ η L k) = θ*L*mat3 η^(k+1) := by
  rw [ResGeo.hiEnd, valLtOne4, pow_succ, ← mul_assoc, mat3]
  ring
/-- 线性组合证valLtOne4严格单调 -/
theorem strictMonoA (h0:1/2 ≤ θ) (hη:0 < η) (existsCongr:η < 1/4) (hL:0 < L) :
    StrictMono (valLtOne4 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (oneLtMat hη existsCongr).1 h)
    (mul_pos (by linarith) hL)) (by linarith)
/-- 线性组合证θ对差的封闭性 -/
theorem matIdBd5 (h0:1/2 ≤ θ) (h1:θ < 1) (hη:0 < η) (existsCongr:η < 1/4) :
    θ*mat3 η^countA θ η ≤ 1 ∧ 1-η ≤ θ*mat3 η^countA θ η ∧ (countA θ η:ℝ) ≤ 2/η := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMat hη existsCongr
  have hθ:0 < θ := by linarith
  have hw:0 < ResGeo.winMass η := by linarith
  have hLogEqLogNonneg_60:0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have hLogEqLogLeLog_22:Real.log θ⁻¹ ≤ 1 := by
    have:θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below:(countA θ η:ℝ) ≤ Real.log θ⁻¹/ResGeo.winMass η := Nat.floor_le (div_nonneg hLogEqLogNonneg_60 hw.le)
  have above:Real.log θ⁻¹/ResGeo.winMass η < (countA θ η+1:ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power: ∀ k:ℕ, Real.log (mat3 η^k) = k*ResGeo.winMass η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last:θ*mat3 η^countA θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos:0 < θ*mat3 η^countA θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (countA θ η))]
variable (h0:1/2 ≤ θ) (h1:θ < 1) (hη:0 < η) (existsCongr:η < 1/4) (hL:0 < L)
include h0 h1 hη existsCongr hL
/-- 推出L/2≤l∧ResGeo.hiEnd η l≤L -/
theorem memPosMem: ∀ l ∈ cardLI θ η L, L/2 ≤ l ∧ ResGeo.hiEnd η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (oneLtMat hη existsCongr).1.le
  have pos:0 < θ*L := mul_pos (by linarith) hL
  constructor
  · rw [valLtOne4, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [matId2L]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k+1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (matIdBd5 h0 h1 hη existsCongr).1 hL.le]
omit h1 in
/-- 用ResGeo.lo控制ResGeo.hiEnd -/
theorem hlImMem: ∀ l ∈ cardLI θ η L, ∀ l' ∈ cardLI θ η L, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [matId2L, matIdL existsCongr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLtMat hη existsCongr).1.le
    ((strictMonoA h0 hη existsCongr hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le
omit hL in
/-- 用2/η控制基数 -/
theorem cardBd16:((cardLI θ η L).card:ℝ) ≤ 2/η := by
  refine le_trans ?_ (matIdBd5 h0 h1 hη existsCongr).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
omit h1 in
/-- 把基数和化为和式 -/
theorem sumEqRange3 (f:ℝ → ℝ) :
    ∑ l ∈ cardLI θ η L, f (ResGeo.lo η l) = ∑ k ∈ Finset.range (countA θ η), f (θ*L*mat3 η^k) := by
  rw [cardLI, Finset.sum_image (strictMonoA h0 hη existsCongr hL).injective.injOn]
  simp only [matIdL existsCongr]
/-- 用3*η*L控制和式之差 -/
theorem sumLeMul4: |∑ l ∈ cardLI θ η L, ResGeo.lo η l*ResGeo.winMass η-(1-θ)*L| ≤ 3*η*L := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMat hη existsCongr
  obtain ⟨c₁, c₂, -⟩ := matIdBd5 h0 h1 hη existsCongr
  obtain ⟨s₁, s₂⟩ := rangeBd27 (mul_pos (by linarith:0 < θ) hL).le (one_pos.trans r₁) (countA θ η)
  rw [sumEqRange3 h0 hη existsCongr hL (· * ResGeo.winMass η)]
  change |∑ k ∈ _, _*Real.log (mat3 η)-_| ≤ _
  set S := ∑ k ∈ Finset.range (countA θ η), θ*L*mat3 η^k*Real.log (mat3 η)
  have S₀:0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have rat4:η*S ≤ η*L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith
/-- 用3*η*L^2控制和式之差 -/
theorem rangeBdNonneg :
    |∑ l ∈ cardLI θ η L, ResGeo.lo η l^2*ResGeo.winMass η-(1-θ^2)/2*L^2| ≤ 3*η*L^2 := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMat hη existsCongr
  obtain ⟨c₁, c₂, -⟩ := matIdBd5 h0 h1 hη existsCongr
  obtain ⟨s₁, s₂⟩ := rangeBd27 (sq_nonneg (θ*L)) (pow_pos (one_pos.trans r₁) 2) (countA θ η)
  rw [sumEqRange3 h0 hη existsCongr hL (· ^ 2*ResGeo.winMass η)]
  set S := ∑ k ∈ Finset.range (countA θ η), (θ*L*mat3 η^k)^2*ResGeo.winMass η
  have valuationDistinct_2: ∑ k ∈ Finset.range (countA θ η), (θ*L)^2*(mat3 η^2)^k*Real.log (mat3 η^2) = 2*S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2*(_*Real.log (mat3 η))
    push_cast
    ring
  have last:(θ*L)^2*(mat3 η^2)^countA θ η = (θ*mat3 η^countA θ η)^2*L^2 := by
    rw [pow_right_comm]
    ring
  rw [valuationDistinct_2, last] at s₁ s₂
  set u := θ*mat3 η^countA θ η
  have S₀:0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁:u^2*L^2 ≤ 1*L^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂:(1-2*η)*L^2 ≤ u^2*L^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃:mat3 η^2*(2*S) ≤ (1+3*η)*(2*S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have rat4:η*(2*S) ≤ η*L^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ*L)]) hη.le
  have hRed3:0 ≤ η*L^2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith
end APF.Ultralimits.BddDeg
end
end

/- P.M51185 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime]
/-- 由GsGeo构造ResGG -/
abbrev ResGG (p:ℕ) [Fact p.Prime] := GsGeo (AlgebraicClosure (ZMod p))
namespace DupIsDns
variable {M:FMS.{0} (PFC p)} (N:Finset (OnePoint (ZMod p))) {z z':OnePoint (ZMod p) → M.F}
/-- 将invFun值化为v -/
private theorem invEqU (v:OnePoint (ZMod p)):Function.invFun (ptEmb (K := PFC p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
/-- 逐项相加控制距离 -/
theorem distBd81 (z z':OnePoint (ZMod p) → M.F) (s) :
    dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [fibZMod, Finset.sum_map, invEqU] using distBd8 p (N.map (ptEmb p))
    (fun v => z (Function.invFun (ptEmb p) v)) (fun v => z' (Function.invFun (ptEmb p) v)) (ptEmb p s)
/-- 改写证z换成z'不改变fibZMod -/
theorem memInvFunEq (h: ∀ v ∈ N, z v = z' v) (s):fibZMod p N z s = fibZMod p N z' s :=
  dist_le_zero.1 ((distBd81 N z z' s).trans_eq (Finset.sum_eq_zero fun v hvAux => by rw [h v hvAux, dist_self]))
/-- 化简证fibZMod与box换序 -/
theorem card18 {n n':M.F} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N, L2F.stepCan n n' (z v)) (c:ℝ≥0) (s) :
    fibZMod p N (fun v => (APF.RMA.box (z v) (c • n))) s = (APF.RMA.box (fibZMod p N z s) (((N.card:ℝ≥0)*c) • n)) := by
  have comapBdL: ∀ v ∈ N.map (ptEmb (K := PFC p) p), L2F.stepCan n n' (z (Function.invFun (ptEmb p) v)) := fun v hvAux => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvAux
    rw [invEqU]
    exact hk u hu
  simpa only [fibZMod, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum6 p _ _ (ptEmb p s) hn comapBdL fun _ => c
end DupIsDns
open DupIsDns
variable {W:ResGG p}
/-- 将数乘写作fibZMod值 -/
theorem actSmGt (g:MixRen) (N) (z:OnePoint (ZMod p) → W.M.F) (s):g • fibZMod p N z s = fibZMod p N (fun v => g • z v) s :=
  (appRange p _ _ _ (W.act.hom g) (W.rank_act g Unit)).symm
/-- 验证条件集满足ConeCone -/
theorem smMatMem (S:Set MixRen):ConeCone {y:W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(cl2 S).1, (cl2 S).2, fun N z s hz g hg => by
    rw [actSmGt]
    exact DupIsDns.memInvFunEq (N := N) (fun v hvAux => hz v hvAux g hg) s⟩
/-- 验证条件集满足ConeCone -/
theorem smMat36 {Γ:Type} (Z:MSS → Γ):ConeCone {y:W.M.F | StabFix Z y} := smMatMem {g | moveVar g Z = Z}
/-- 改写证fibZMod与box换序 -/
theorem card24 [W.IsDense] {Γ Δ:Type} [Fintype Γ] {T:MSS → Γ} {Z:MSS → Δ} (hT:LocU T) (h:Indep T Z) (N)
    (y:OnePoint (ZMod p) → W.M.F) (hy: ∀ v ∈ N, StabFix Z (y v)) (c:ℝ≥0) (s) :
    fibZMod p N (fun v => (APF.RMA.box (y v) (c • entF W T))) s = (APF.RMA.box (fibZMod p N y s) (((N.card:ℝ≥0)*c) • entF W T)) := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeE h
  rw [← hB.top]
  exact card18 N B.topA (fun v hvAux => InrD.lam4 ((hy v hvAux).exMvPEval hZImpl)) c s
/-- 验证条件集满足SmulCone -/
theorem DupIsDns.tendstoGtTop15 (g:ℕ → MixRen) :
    SmulCone {q:W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, valEqZero4] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (RMA.contGe.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, isoWithEq, Function.comp_def] using
      (contGt.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, opTgt⟩ := Metric.mem_closure_iff.1 hq (ε/3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε/3) (by positivity)] with n hn
    have h₁:dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂:dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum:Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v hvAux => tendsto_iff_dist_tendsto_zero.1 (h v hvAux)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [actSmGt]
    exact distBd81 N _ _ s
namespace WtModel
variable (B:WtModel p W.M) (g:MixRen)
/-- 作用保持秩 -/
theorem actApp3 (ι:Type) [Fintype ι] (S:B.M₀.Sub ι) :
    FMS.rank (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FMS.rank S := (W.rank_act g ι _).trans (B.rank_app ι S)
/-- 以映射复合构造move -/
def move:WtModel p W.M := { B with φ := (W.act.hom g).comp B.φ, rank_app := B.actApp3 g }
/-- 推出(B.move g).F γ d=g•B.F γ d -/
theorem move6 (γ d):(B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (valEqZero4 g).symm]
/-- 分类，把H化为数乘 -/
theorem move9 (γ φ):(B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (valEqZero4 g).symm]
end WtModel
end APF.ResGeo
end
end

/- P.M33476 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- 取值为linearForm p ι d.1 ω -/
def kerValues (ι:ℕ ↪ ℕ) (i:ℕ) (φ:FpDual p):MSS → ({d:FpSpace p // IsSuppBelow p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => linearForm p ι d.1 ω
namespace DupIsDns
/-- 高斯模型中有2≤p -/
theorem logLeLog:2 ≤ p := (Fact.out:p.Prime).two_le
/-- 改写证核对smSz11的box变换 -/
theorem smSz11 [W.IsDense] {Γ:Type} {Z:MSS → Γ} {I J:Finset MAI} (hZImpl:DependsOn Z (I:Set MAI))
    (hd:Disjoint I J):(APF.RMA.box (entF W (pairV Z (smSz J))) (negFil W (I ∪ J))) = (APF.RMA.box (entF W Z) (negFil W I)) := by
  have hJA:DependsOn (smSz J) (J:Set MAI) := dependsIffInr.2 le_rfl
  have topA := smSz3 (W := W) (I ∪ J)
  have par: ∀ {y:W.M.F}, RenamingDisjoint (I ∪ J) y → RMA.BindD (negFil W (I ∪ J)) (entF W (smSz (I ∪ J))) y := fun hy =>
    BindD.symm ((topA.sEqStep _).1 hy.comapBdL)
  rw [(entropyindep (indepA hZImpl hJA hd)).1, unionE hd]
  exact BindD.elimA ((boxMidEqL _ _).trans topA)
    (par (((smMat3 ⟨I, hZImpl⟩).renamingZ hZImpl).mono Finset.subset_union_left))
    (par (((smMat3 ⟨J, hJA⟩).renamingZ hJA).mono Finset.subset_union_right))
/-- 推出g•negFil W I=negFil W I -/
theorem oneSmulEq {g:MixRen} {I:Finset MAI} (hg:Renaming g.1 I):g • negFil W I = negFil W I :=
  (InrD.subBackEq (B := ⟨g, I⟩) (B' := InrD.cardLeMul I) hg.valBdE.2).trans (one_smul _ _)
variable (ι:ℕ ↪ ℕ)
/-- 将coordIdx p (ι l)代入s.image -/
def cardLeMul (p:ℕ) (ι:ℕ ↪ ℕ) (s:Finset ℕ):Finset MAI := s.image fun l => coordIdx p (ι l)
/-- 取值为linearForm p ι d.1 ω -/
def fmA (S:Set (FpSpace p)):MSS → (S → ZMod p) := fun ω d => linearForm p ι d.1 ω
/-- 用条件集定义hyp -/
def hyp (s:Finset ℕ) (φ:FpDual p):Set (FpSpace p) := {d | d.support ⊆ s ∧ φ d = 0}
/-- 要求φ (Finsupp.single l 1)=0 -/
def LowS (s:Finset ℕ) (φ:FpDual p):Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
/-- 由APF.RMA.box构造fm2 -/
def fm2 (W:ResGG p) (ι:ℕ ↪ ℕ) (s:Finset ℕ) (φ:FpDual p):W.M.F :=
  (APF.RMA.box (entF W (fmA ι (hyp s φ))) (negFil W (cardLeMul p ι s)))
/-- 化简证LowS的等价判据 -/
theorem finsuppEqZero {i:ℕ} {φ:FpDual p} :
    LowS (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [LowS]
omit [Fact p.Prime] in
/-- 证明cardLeMul保持并 -/
theorem union10 (s t:Finset ℕ):cardLeMul p ι (s ∪ t) = cardLeMul p ι s ∪ cardLeMul p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
/-- 由同余性证明disjoint4 -/
theorem disjoint4 {s t:Finset ℕ} (h:Disjoint s t):Disjoint (cardLeMul p ι s) (cardLeMul p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h
/-- 按定义求linearForm的值 -/
theorem evalE11 (d:FpSpace p) (ω:MSS) :
    linearForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coordVar p (ι l) ω) d := rfl
/-- 化简证coordVar的等价判据 -/
theorem coordIff {l:ℕ} {ω ω':MSS}:coordVar p l ω = coordVar p l ω' ↔ ω (coordIdx p l) = ω' (coordIdx p l) := by
  have h:Setoid.ker (coordVar p l) = coordPart {coordIdx p l} := coordAuxL logLeLog l
  change Setoid.ker (coordVar p l) ω ω' ↔ _
  rw [h, ILeSqLe.valBdIff]; simp
/-- 化简证smSz的等价判据 -/
theorem smIffCoord {s:Finset ℕ} {ω ω':MSS} :
    smSz (cardLeMul p ι s) ω = smSz (cardLeMul p ι s) ω' ↔ ∀ l ∈ s, coordVar p (ι l) ω = coordVar p (ι l) ω' := by
  simp only [coordIff]
  exact ElimH.valBdIff.trans Finset.forall_mem_image
variable {ι}
/-- ω换成ω'不改变linearForm -/
theorem finsuppSumCongrEq {d:FpSpace p} {ω ω':MSS} (h: ∀ l ∈ d.support, coordVar p (ι l) ω = coordVar p (ι l) ω') :
    linearForm p ι d ω = linearForm p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
/-- 验证高斯模型的DependsOn -/
theorem dependsOn8 {d:FpSpace p} {s:Finset ℕ} (h:d.support ⊆ s) :
    DependsOn (linearForm p ι d) (cardLeMul p ι s:Set MAI) := fun _ _ e => finsuppSumCongrEq fun _ hl =>
  coordIff.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
/-- 推出Loc (linearForm p ι d) -/
theorem loc8 (d:FpSpace p):Loc (linearForm p ι d) := ⟨_, dependsOn8 subset_rfl⟩
/-- 逐点验证DependsOn -/
theorem dependsFm (s:Finset ℕ) (φ:FpDual p):DependsOn (fmA ι (hyp s φ)) (cardLeMul p ι s:Set MAI) :=
  fun _ _ e => funext fun d => dependsOn8 d.2.1 e
/-- ω换成ω'不改变linearForm -/
theorem evalMapEq {S:Set (FpSpace p)} {ω ω':MSS} (h: ∀ d ∈ S, linearForm p ι d ω = linearForm p ι d ω') {d:FpSpace p}
    (hd:d ∈ Submodule.span (ZMod p) S):linearForm p ι d ω = linearForm p ι d ω' := by
  simp only [evalE11] at h ⊢
  exact LinearMap.eqOn_span h hd
/-- 逐点证核对fmA对entF的影响 -/
theorem fmId2 {S:Set (FpSpace p)} {d:FpSpace p} (hd:d ∈ S) (h:S ⊆ Submodule.span (ZMod p) {d}) :
    entF W (fmA ι S) = entF W (linearForm p ι d) :=
  leBdEq (fun _ _ e => funext fun d' => evalMapEq (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩
/-- 改写得φ d=0 -/
theorem valEqZero129 {φ:FpDual p} {d:FpSpace p} (h: ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0):φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, smul_zero]
/-- 逐点证核对fmA对entF的影响 -/
theorem fm4 {s t:Finset ℕ} {φ:FpDual p} (h: ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    entF W (fmA ι (hyp (s ∪ t) φ)) = entF W (pairV (fmA ι (hyp s φ)) (smSz (cardLeMul p ι t))) := by
  refine leBdEq (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have signE: ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have opTgt:d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, valEqZero129 fun l hl => h l (signE l hl), add_zero] at ker
    change linearForm p ι d ω = linearForm p ι d ω'
    rw [← sum, fmEqSym]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, opTgt⟩)
      (finsuppSumCongrEq fun l hl => (smIffCoord ι).1 (congrArg Prod.snd e) l (signE l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (smIffCoord ι).2 fun l hl => ?_
    rw [← finsuppEqCoord]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
/-- 将数乘写作APF.RMA.box值 -/
theorem fmEqLoc (g:MixRen) (s:Finset ℕ) (φ:FpDual p) :
    g • fm2 W ι s φ = (APF.RMA.box (entF W (moveVar g (fmA ι (hyp s φ)))) (g • negFil W (cardLeMul p ι s))) := by
  rw [fm2, isoWithEq, locE g ⟨_, dependsFm s φ⟩]
/-- 验证高斯模型的RenamingDisjoint -/
theorem locZ {d:FpSpace p} {s:Finset ℕ} (h:d.support ⊆ s):RenamingDisjoint (cardLeMul p ι s) (entF W (linearForm p ι d)) :=
  (smMat3 (loc8 d)).renamingZ (dependsOn8 h)
/-- 构造RenamingDisjoint所需见证 -/
theorem fm5 (s:Finset ℕ) (φ:FpDual p):RenamingDisjoint (cardLeMul p ι s) (entF W (fmA ι (hyp s φ))) :=
  (smMat3 ⟨_, dependsFm s φ⟩).renamingZ (dependsFm s φ)
/-- 推出RenamingDisjoint I (negFil W I) -/
theorem leTopMat (I:Finset MAI):RenamingDisjoint I (negFil W I) := move4 (PathP.smCond2 le_top)
/-- 推出IsPolar (negFil W I) -/
theorem matH11 (I:Finset MAI):IsPolar (negFil W I) := mat6 ⟨I, PathP.smCond2 le_top⟩
/-- 验证高斯模型的RenamingDisjoint -/
theorem fm3 (s:Finset ℕ) (φ:FpDual p):RenamingDisjoint (cardLeMul p ι s) (fm2 W ι s φ) :=
  (clA _).1.box _ (fm5 s φ) _ (leTopMat _)
variable [W.IsDense]
/-- 化简得IsPolar (fm2 W ι s φ) -/
theorem matFm (s:Finset ℕ) (φ:FpDual p):IsPolar (fm2 W ι s φ) := by
  have top:DependsOn (smSz (cardLeMul p ι s)) (cardLeMul p ι s:Set MAI) := dependsIffInr.2 le_rfl
  simpa [fm2] using (mat5 (smSz3 (cardLeMul p ι s)) ⟨matH ⟨_, top⟩, (smMat3 ⟨_, top⟩).monoLeft ⟨_, top⟩⟩
    ⟨matH11 _, _, leTopMat _⟩ (matH ⟨_, dependsFm s φ⟩) (fm5 s φ).comapBdL 1).2
/-- 改写得fm2 W ι s φ=fm2 W ι t φ -/
theorem fmE {s t:Finset ℕ} {φ:FpDual p} (hs:LowS s φ) (ht:LowS t φ) :
    fm2 W ι s φ = fm2 W ι t φ := by
  have matEqPlace: ∀ {s:Finset ℕ} (t:Finset ℕ), LowS s φ → fm2 W ι (s ∪ t) φ = fm2 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, fm2, fm4 fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      union10, smSz11 (dependsFm s φ) (disjoint4 ι Finset.disjoint_sdiff), fm2]
  rw [← matEqPlace t hs, ← matEqPlace s ht, Finset.union_comm]
end DupIsDns
end APF.ResGeo
end
end

/- P.M18189 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
namespace DupIsDns
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {ι:ℕ ↪ ℕ}
/-- 高斯模型中有LowS t φ -/
theorem LowS.mono {s t:Finset ℕ} {φ:FpDual p} (h:LowS s φ) (hst:s ⊆ t):LowS t φ :=
  fun l hl => h l fun hs => hl (hst hs)
/-- 由单调性证明atTopRange -/
theorem atTopRange {φ:FpDual p} (h:NZFS p φ): ∀ᶠ n in atTop, LowS (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => finsuppEqZero.2
/-- 由单调性得NZFS p φ -/
theorem LowS.cofiniteEqTopCofinite {s:Finset ℕ} {φ:FpDual p} (h:LowS s φ) (h₀:φ ≠ 0):NZFS p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
/-- 化简验证LowS -/
theorem finsuppEqNe (l:ℕ):LowS {l} (coordFn p l) := fun m hm => by
  simp [coordFn, Finsupp.single_eq_of_ne' (by simpa using hm:m ≠ l)]
/-- 由fm2构造rangeInf -/
def rangeInf (W:ResGG p) (ι:ℕ ↪ ℕ) (φ:FpDual p):W.M.F :=
  fm2 W ι (Finset.range (sInf {n | LowS (Finset.range n) φ})) φ
/-- 推出rangeInf W ι φ=fm2 W ι s φ -/
theorem rangeSInfE [W.IsDense] {s:Finset ℕ} {φ:FpDual p} (h:LowS s φ):rangeInf W ι φ = fm2 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact fmE (Nat.sInf_mem (s := {n | LowS (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
/-- 把rangeInf化为negFil -/
theorem rangeInf5 [W.IsDense] (l:ℕ):rangeInf W ι (coordFn p l) = negFil W (cardLeMul p ι {l}) := by
  rw [rangeSInfE (finsuppEqNe l), fm2, fmId2 (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    leBdEq (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, valEqZero20, xIdL]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
/-- 核对linearForm对entF的影响 -/
theorem smSz13 (l:ℕ):entF W (linearForm p ι (e p l)) = entF W (smSz (cardLeMul p ι {l})) := by
  rw [e, finsuppEqCoord]
  exact leBdEq (fun _ _ h => (smIffCoord ι).1 h l (by simp)) fun _ _ h => (smIffCoord ι).2 (by simpa using h)
/-- 以映射复合构造suppAlg -/
def suppAlg (ι:ℕ ↪ ℕ):evGL p →* MixRen :=
  (stabRenaming p ι).comp (Subgroup.inclusion (show evGL p ≤ stabGL (ZMod p) from fun _ h => h))
/-- 把moveVar化为linearForm -/
theorem locE11 (g:evGL p) (d:FpSpace p):moveVar (suppAlg ι g) (linearForm p ι d) = linearForm p ι (g.1 d) :=
  matZModE2 ι logLeLog ⟨g.1, g.2⟩ d
/-- 由hom和one构造arActA -/
def arActA (W:ResGG p) (ι:ℕ ↪ ℕ):Action (evGL p) W.M where
  hom := (W.act.comapSm (suppAlg ι)).hom
  one := (W.act.comapSm (suppAlg ι)).one
  mul := (W.act.comapSm (suppAlg ι)).mul
  rank_hom_app g := W.rank_act (suppAlg ι g)
/-- 按定义，把smul化为数乘 -/
theorem arAct80 (g:evGL p) (y:W.M.F):(arActA W ι).smul g y = suppAlg ι g • y := rfl
/-- 改写得IsSuppBelow p n (g.1 d) -/
theorem sumSum {g:stabGL (ZMod p)} {n:ℕ} (hg:stabGL.ActsBelow g n) {d:FpSpace p} (hd:IsSuppBelow p n d):IsSuppBelow p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))
/-- 逐点，将数乘写作rangeInf值 -/
theorem rangeInf4 [W.IsDense] (g:evGL p) {φ:FpDual p} (hφ:NZFS p φ) :
    suppAlg ι g • rangeInf W ι φ = rangeInf W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((atTopRange hφ).and
    ((stabGL.atTopSg ⟨g.1, g.2⟩).and (stabGL.atTopSg ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn':LowS (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := finsuppEqZero.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (finsuppEqZero.1 hn l hl)
  rw [rangeSInfE hn, rangeSInfE hn', fmEqLoc, fm2,
    oneSmulEq (g := suppAlg ι g) (I := cardLeMul p ι (Finset.range n)) (renamingMod ι logLeLog hg)]
  have val: ∀ ω d, moveVar (suppAlg ι g) (fmA ι (hyp (Finset.range n) φ)) ω d = linearForm p ι (g.1 d) ω :=
    fun ω d => congrFun (locE11 g d.1) ω
  refine congrArg (fun t => APF.RMA.box t _) ?_
  refine leBdEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_
  · rw [val, val]
    exact congrFun h ⟨g.1 d, sumSum hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, sumSum hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this
/-- c•φ换成φ不改变rangeInf -/
theorem rangeInf3 {c:ZMod p} (hc:c ≠ 0) (φ:FpDual p):rangeInf W ι (c • φ) = rangeInf W ι φ := by
  have exComputableCase: ∀ s, LowS s (c • φ) ↔ LowS s φ := fun s => by simp [LowS, hc]
  have ker: ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [rangeInf, exComputableCase]
  rw [fm2, ker, fm2]
/-- 推出LocU (linearForm p ι d) -/
theorem liIffLin {d:FpSpace p} (hd:d ≠ 0):LocU (linearForm p ι d) :=
  (iffIndep.1 (signFinGt ι (fun _:Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
/-- 验证高斯模型的LocU -/
theorem finLI {d d':FpSpace p} (h:LinearIndependent (ZMod p) ![d, d']) :
    LocU (pairV (linearForm p ι d) (linearForm p ι d')) :=
  (signFinGt ι _ h).comp (uniqueSymmApply (finTwoArrowEquiv _))
/-- 化简证ZMod线性无关 -/
theorem liZMod3:LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
/-- 将entF值化为entF W E -/
theorem mul214 {c:ZMod p} (hc:c ≠ 0) (E:MSS → ZMod p):entF W (fun ω => c*E ω) = entF W E :=
  leBdEq (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
/-- 改写证核对entF对box的影响 -/
theorem add276 {d d':FpSpace p} (h:LinearIndependent (ZMod p) ![d, d']) :
    (APF.RMA.box (entF W (linearForm p ι (d+d'))) (entF W (linearForm p ι d'))) = (APF.RMA.box (entF W (linearForm p ι d)) (entF W (linearForm p ι d'))) := by
  rw [fmEqSym]
  exact sm68 _ _ (finLI h)
variable [W.IsDense]
/-- 分类，把rangeInf化为APF.RMA.box -/
theorem rangeInf6 {φ:FpDual p} (hφ:LowS {0, 1} φ) {d:FpSpace p} (hd:d ∈ hyp {0, 1} φ)
    (span: ∀ a b:ZMod p, φ (a • e p 0+b • e p 1) = 0 → ∃ c:ZMod p, c • d = a • e p 0+b • e p 1) :
    rangeInf W ι φ = (APF.RMA.box (entF W (linearForm p ι d)) (negFil W (cardLeMul p ι {0, 1}))) := by
  rw [rangeSInfE hφ, fm2, fmId2 hd]
  rintro d' ⟨sub, ker⟩
  have finsuppEqAdd:d' = d' 0 • e p 0+d' 1 • e p 1 := by
    ext l
    by_cases h₀:l = 0
    · simp [e, h₀]
    by_cases h₁:l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [finsuppEqAdd] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)
/-- 核对rangeInf对box的影响 -/
theorem rangeInf2:(APF.RMA.box (rangeInf W ι (coordFn p 0+coordFn p 1)) (rangeInf W ι (coordFn p 1))) =
    (APF.RMA.box (rangeInf W ι (coordFn p 0)) (rangeInf W ι (coordFn p 1))) := by
  have s₀:(e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁:(e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂:(-e p 1+e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀:LowS {0, 1} (coordFn p 0) := (finsuppEqNe 0).mono (by simp)
  have w₁:LowS {0, 1} (coordFn p 1) := (finsuppEqNe 1).mono (by simp)
  have w₂:LowS {0, 1} (coordFn p 0+coordFn p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have topA := smSz3 (W := W) (cardLeMul p ι {0, 1})
  have valEqZero32 := (boxMidEqL _ _).trans topA
  have par: ∀ {d:FpSpace p}, d.support ⊆ {0, 1} → RMA.BindD _ _ (entF W (linearForm p ι d)) := fun hd =>
    BindD.symm ((topA.sEqStep _).1 (locZ hd).comapBdL)
  have valuationDistinct_2: ∀ {d d':FpSpace p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (APF.RMA.box (APF.RMA.box (entF W (linearForm p ι d)) (negFil W (cardLeMul p ι {0, 1}))) (APF.RMA.box (entF W (linearForm p ι d')) (negFil W (cardLeMul p ι {0, 1})))) =
      (APF.RMA.box (APF.RMA.box (APF.RMA.box (entF W (linearForm p ι d)) (entF W (linearForm p ι d'))) (negFil W (cardLeMul p ι {0, 1}))) (negFil W (cardLeMul p ι {0, 1}))) :=
    fun hd hd' => by
      rw [← BindD.elimA valEqZero32 (BindD.box valEqZero32 (par hd) (matSmul valEqZero32)) (par hd'), boxMidEqL _ (entF W _),
        ← BindD.elimA valEqZero32 (par hd') (par hd), boxMidEqL (entF W _) (entF W _)]
  have indep:LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [rangeInf6 w₂ ⟨s₂, by simp [e, coordFn]⟩, rangeInf6 w₁ ⟨s₀, by simp [e, coordFn]⟩,
    rangeInf6 w₀ ⟨s₁, by simp [e, coordFn]⟩, valuationDistinct_2 s₂ s₀, valuationDistinct_2 s₁ s₀, add276 indep, ← neg_one_smul (ZMod p) (e p 1),
    mulEqMvP, mul214 (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, coordFn] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, coordFn] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a+b = 0 by simpa [e, coordFn] using h)]
      module⟩
/-- 由d和H构造rootIff2 -/
def rootIff2 (W:ResGG p) [W.IsDense] (ι:ℕ ↪ ℕ):PHM (arActA W ι) where
  F d := entF W (linearForm p ι d)
  H := rangeInf W ι
  smul_F g d _ := by rw [arAct80, locE _ (loc8 d), locE11]
  smul_H g _ hφ := rangeInf4 g hφ
  F_smul c d hc := by rw [mulEqMvP, mul214 hc]
  H_smul _ φ hc := rangeInf3 hc φ
  mean := (matH (loc8 _)).eNNRealLeBall
  antipodal := by
    rw [smSz13, rangeInf5]
    exact smSz3 _
  pairFF0 := (entropyindep (indepIff.1 (finLI liZMod3)).2.2).2
  conePairing_F_H_eq_zero := by
    rw [rangeInf5]
    exact matEqZero6 (disjoint4 ι (by simp)) (matH (loc8 _))
      (locZ Finsupp.support_single_subset) (leTopMat _)
  conePairing_H_H_eq_zero := by
    rw [rangeInf5, rangeInf5]
    exact matEqZero6 (disjoint4 ι (by simp)) (matH11 _) (leTopMat _) (leTopMat _)
  box_F_add_self_left := add276 liZMod3
  box_H_add_self_left := rangeInf2
end DupIsDns
end APF.ResGeo
end
end

/- P.M75744 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
namespace DupIsDns
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {ι ι':ℕ ↪ ℕ}
/-- 逐点，把linearForm化为和式 -/
theorem range13 {n:ℕ} {d:FpSpace p} (hd:IsSuppBelow p n d) :
    linearForm p ι d = fun ω => ∑ α:Fin n, d α*coordVar p (ι α) ω := funext fun ω => by
  rw [linearForm, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
/-- 最终有IsSuppBelow p n d -/
theorem atTop20 (d:FpSpace p): ∀ᶠ n in atTop, IsSuppBelow p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
/-- 核验高斯模型中的Disjoint -/
theorem disjoint9 {s:Finset ℕ} {I:Finset MAI} (h: ∀ l ∈ s, coordIdx p (ι l) ∉ I) :
    Disjoint (cardLeMul p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
/-- 由同余性证明iNotMem3 -/
theorem iNotMem3 (ι:ℕ ↪ ℕ) (I:Finset MAI): ∀ᶠ l in atTop, coordIdx p (ι l) ∉ I := by
  have inj:Function.Injective fun l => coordIdx p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem
/-- 选取g满足IsSuppBelow -/
theorem isUnitLeMul (ι:ℕ ↪ ℕ) {n:ℕ} {B:InrD} {E:Fin n → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
    (hB:B.Is fun ω α => E α ω): ∃ g:MixRen,
      (∀ d, IsSuppBelow p n d → moveVar g (linearForm p ι d) = fun ω => ∑ α:Fin n, d α*E α ω) ∧
        g • negFil W (cardLeMul p ι (Finset.range n)) = B.exAlgClos W := by
  obtain ⟨g, hg, evalEqFderiv⟩ := InrD.mvPEqSz logLeLog hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [range13 hd, ← hg]
    rfl
  · rw [← InrD.subBackEq evalEqFderiv, InrD.exAlgClos]
    congr 2
    ext m
    simp [cardLeMul, Fin.exists_iff]
/-- 选取g使g.1 (e p 0)=d -/
theorem dId5 {d:FpSpace p} (hd:d ≠ 0): ∃ g:evGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩: ∃ φ:FpDual p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h:d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have:l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨coordFn p 0+coordFn p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, coordFn, this],
        by simpa [coordFn, h] using hl⟩
      simp [e, coordFn, hn.ne, hn.ne_zero.symm]
    · exact ⟨coordFn p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, coordFn, hn.ne], by simp [e, coordFn], h⟩
  let f:FpSpace p →ₗ[ZMod p] FpSpace p := LinearMap.id+φ.smulRight (d-e p 0)
  let f':FpSpace p →ₗ[ZMod p] FpSpace p := LinearMap.id-φ.smulRight ((φ d)⁻¹ • (d-e p 0))
  have inv:f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]
omit [Fact (Nat.Prime p)] in
/-- 高斯模型中有IsBddWt p 1 -/
theorem constBase:IsBddWt p 1 := IsBddWt.const 1
variable [W.IsDense]
/-- 由M₀和mass构造outPr -/
def outPr (W:ResGG p) [W.IsDense] (ι:ℕ ↪ ℕ):WtModel p W.M where
  M₀ := W.M
  mass := W.mass
  a := arActA W ι
  X := rootIff2 W ι
  B := (msEqIoc W.mass (rootIff2 W ι)).some
  φ := SMS.Hom.idA _
  rank_app _ _ _ := rfl
/-- 把F化为entF -/
theorem outPr2 {d:FpSpace p} (hd:d ≠ 0):(outPr W ι).F 1 d = entF W (linearForm p ι d) := (outPr W ι).allE hd
/-- 把H化为fm2 -/
theorem outEqFm {φ:FpDual p} (h₀:φ ≠ 0) {s:Finset ℕ} (hs:LowS s φ) :
    (outPr W ι).H 1 φ = fm2 W ι s φ := ((outPr W ι).range17 (hs.cofiniteEqTopCofinite h₀)).trans (rangeSInfE hs)
variable {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ)
include hγ
/-- 把数乘化为F -/
theorem outPr3 (g:evGL p) {d:FpSpace p} (hd:d ≠ 0):suppAlg ι g • (outPr W ι).F γ d = (outPr W ι).F γ (g.1 d) := by
  rw [WtModel.F, WtModel.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((outPr W ι).B.ofWt ⟨γ, hγ⟩).smul_F g d hd
/-- 构造StabFix所需见证 -/
theorem smPr {d₀:FpSpace p} (h₀:d₀ ≠ 0):StabFix (linearForm p ι d₀) ((outPr W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, signE⟩ :=
    ((atTop20 d₀).and (eventually_forall_ge_atTop.2 (iNotMem3 (p := p) ι I))).exists
  refine (outPr W ι).pullIffPullMem (smMatMem {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ hInjEqMvP => ?_) hγ g rfl
  · rintro g rfl
    have ne:c • d₀+d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero:d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix:moveVar g (linearForm p ι d) = linearForm p ι d :=
      Renaming.zId2 hI (disjoint9 fun l mem => signE l (hl l mem)).symm (dependsOn8 subset_rfl)
    rw [outPr2 ne]
    refine smMat3 (loc8 _) g (funext fun ω => ?_)
    simp only [fmEqSym, mulEqMvP]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (atTopRange hφ).exists
    have exComputableCase:LowS (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (hInjEqMvP l) fun h => hn l (by simpa [h] using hl)
    rw [outEqFm hφ.1 exComputableCase]
    exact fm3 _ φ g I hI (disjoint9 fun l hl => signE l (Finset.mem_Ico.1 hl).1)
omit hγ in
/-- 选取函数g满足Tendsto -/
theorem dNeTendsto (W:ResGG p) [W.IsDense] (ι ι':ℕ ↪ ℕ): ∃ g:ℕ → MixRen,
    (∀ d, ∀ᶠ n in atTop, moveVar (g n) (linearForm p ι d) = linearForm p ι' d) ∧ ∀ γ, IsBddWt p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (outPr W ι).F γ d) atTop (𝓝 ((outPr W ι').F γ d)) := by
  choose g hg neg using fun n =>
    isUnitLeMul (W := W) ι (coordGt logLeLog (Fin.valEmbedding.trans ι')) (rangeGtCoord ι' (logLeLog (p := p)) n)
  have carry: ∀ n d, IsSuppBelow p n d → moveVar (g n) (linearForm p ι d) = linearForm p ι' d := fun n d hd =>
    (hg n d hd).trans (range13 hd).symm
  refine ⟨g, fun d => (atTop20 d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((outPr W ι).toLinMapMem (outPr W ι') (tendstoGtTop15 g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀:d ≠ 0 := fun h => hd (by simp [h, IsSuppBelow])
    refine tendsto_const_nhds.congr' ((atTop20 d).mono fun n hn => ?_)
    exact (outPr2 h₀).trans (by simp only [outPr2 h₀, locE _ (loc8 d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((atTopRange hφ).mono fun n hn => ?_)
    refine (outEqFm hφ.1 hn).trans ?_
    have:moveVar (g n) (fmA ι (hyp (Finset.range n) φ)) = fmA ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [outEqFm hφ.1 hn, fmEqLoc, this, neg]
    exact congrArg (APF.RMA.box _) (one_smul _ _).symm
omit hγ in
/-- 推出(outPr W ι).m=(outPr W ι').m -/
theorem outPrE (W:ResGG p) [W.IsDense] (ι ι':ℕ ↪ ℕ):(outPr W ι).m = (outPr W ι').m := by
  obtain ⟨g, -, lim⟩ := dNeTendsto W ι ι'
  have h₀:e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have coneMemNe := (constBase (p := p)).indicatorA hI
  have statement_eq_proof_type := (contGtMat.tendsto _).comp ((lim _ coneMemNe _ h₀).prodMk_nhds (lim 1 constBase _ h₀))
  have mass: ∀ ι, cPair ((outPr W ι).F (I.indicator 1) (e p 0)) ((outPr W ι).F 1 (e p 0)) = (outPr W ι).m.real I :=
    fun ι => by
      rw [WtModel.matEqInt _ coneMemNe constBase h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h:μ ∈ I <;> simp [h]
  simp only [Function.comp_def, mat11, mass] at statement_eq_proof_type
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds statement_eq_proof_type)
/-- 把F化为locA3 -/
theorem outEqLoc (ι ι':ℕ ↪ ℕ) {d:FpSpace p} (hd:d ≠ 0) :
    (outPr W ι').F γ d = locA3 (linearForm p ι (e p 0)) ((outPr W ι).F γ (e p 0)) (linearForm p ι' d) := by
  have h₀:e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := smPr (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := dId5 hd
  obtain ⟨g, carry, lim⟩ := dNeTendsto W ι ι'
  rw [← outPr3 hγ h h₀, ← locE11, ← (eqvEqY (liIffLin h₀) fix).1 _ _ (liIffLin h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, loc6 fix]
end DupIsDns
end APF.ResGeo
end
end

/- P.M19709 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 DupIsDns
variable {p:ℕ} [Fact p.Prime]
/-- DigMod含wtFilt及eqv -/
structure DigMod (W:ResGG p) where
  wtFilt:(ℝ → ℝ≥0) → (MSS → ZMod p) → W.M.F
  eqv: ∀ γ, IsBddWt p γ → Eqv (wtFilt γ)
  m:Measure ℝ
  B:(ℕ ↪ ℕ) → WtModel p W.M
  m_B: ∀ ι, (B ι).m = m
  link: ∀ ι γ d, IsBddWt p γ → d ≠ 0 → (B ι).F γ d = wtFilt γ (linearForm p ι d)
  one: ∀ e, LocU e → wtFilt 1 e = entF W e
  H_one: ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = (APF.RMA.box (entF W (kerValues ι i φ)) (negFil W (coordIndices p ι i)))
/-- 选取g使moveVar g E=E' -/
private theorem loc32 {Γ:Type} [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E') :
    ∃ g:MixRen, moveVar g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 素幂滤过中e p l非零 -/
private theorem algNeZero2 (l:ℕ):e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
variable {W:ResGG p}
/-- 改写证DigMod W非空 -/
theorem nonempModel [W.IsDense]:Nonempty (DigMod W) := ⟨{
  wtFilt γ := locA3 (linearForm p (.refl ℕ) (e p 0)) ((outPr W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (eqvEqY (liIffLin (algNeZero2 0)) (smPr hγ (algNeZero2 0))).1
  m := (outPr W (.refl ℕ)).m
  B := outPr W
  m_B ι := outPrE W ι _
  link ι _ _ hγ hd := outEqLoc hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := loc32 (liIffLin (ι := .refl ℕ) (algNeZero2 0)) hE
    rw [loc6 (smPr constBase (algNeZero2 0)), outPr2 (algNeZero2 0), locE g (loc8 _)]
  H_one _ _ _ h h₀ := outEqFm h₀ (finsuppEqZero.2 h) }⟩
namespace DigMod
variable [W.IsDense] (D:DigMod W) {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
  {e e':MSS → ZMod p}
section MatrixLinearIndependentCondition
variable {ι:ℕ ↪ ℕ}
omit [W.IsDense] in
/-- 把F化为D.wtFilt -/
private theorem moveEqIndicator (ι:ℕ ↪ ℕ) (g:MixRen) (hγ:IsBddWt p γ) {d:FpSpace p} (hd:d ≠ 0) :
    ((D.B ι).move g).F γ d = D.wtFilt γ (moveVar g (linearForm p ι d)) := by
  rw [WtModel.move6, D.link ι γ d hγ hd, D.eqv γ hγ g _ (liIffLin hd)]
omit [W.IsDense] in
/-- 按定义证使D.wtFilt与B.F相等 -/
private theorem natEqMap (he:LocU e): ∃ B:WtModel p W.M, B.m = D.m ∧ ∀ {γ}, IsBddWt p γ →
    D.wtFilt γ e = B.F γ (APF.ResGeo.e p 0) := by
  obtain ⟨g, rfl⟩ := loc32 (liIffLin (ι := .refl ℕ) (algNeZero2 0)) he
  exact ⟨(D.B _).move g, D.m_B _, fun hγ => (D.moveEqIndicator _ g hγ (algNeZero2 0)).symm⟩
omit [W.IsDense] in
/-- 把H化为fm2 -/
private theorem range17 {φ:FpDual p} (h₀:φ ≠ 0) {n:ℕ} (hn:LowS (Finset.range n) φ) :
    (D.B ι).H 1 φ = fm2 W ι (Finset.range n) φ := D.H_one ι φ n (finsuppEqZero.1 hn) h₀
/-- 改写得(D.B ι).SuccCond y -/
private theorem succ8 {I:Finset MAI} (hI: ∀ l, coordIdx p (ι l) ∉ I) {y:W.M.F} (hy:RenamingDisjoint I y) :
    (D.B ι).SuccCond y := by
  refine (D.B ι).succ4 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d constBase hd, D.one _ (liIffLin hd), matE, matEqZero6 (disjoint9 fun l _ => hI l)
      (matH (loc8 d)) (locZ subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (atTopRange hφ).exists
    rw [D.range17 hφ.1 hn, matE,
      matEqZero6 (disjoint9 fun l _ => hI l) (matFm _ φ) (fm3 _ φ) hy]
/-- 化简得(D.B ι).SuccCond y -/
private theorem succH6 (ι:ℕ ↪ ℕ) {y:W.M.F} (hy:IsRenamingInv y):(D.B ι).SuccCond y :=
  D.succ8 (I := ∅) (by simp) fun g _ _ _ => hy g
/-- 取有限线性组合 -/
private def inlE {σ:Type} [Fintype σ] (i:σ ↪ ℕ):(σ → ZMod p) →ₗ[ZMod p] FpSpace p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end MatrixLinearIndependentCondition
omit [GsGeo.IsDense W] in
/-- 改写证μ属于Set.Ico -/
private theorem evalAdj2: ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1:ℝ) p := by
  rw [← D.m_B (.refl ℕ)]
  exact (D.B _).icoEqZero
include hγ
/-- 改写得CtrEqv (D.wtFilt γ) -/
theorem eqvRefl:CtrEqv (D.wtFilt γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := loc32 (liIffLin (ι := .refl ℕ) (algNeZero2 0)) hE
  rw [← D.moveEqIndicator _ g hγ (algNeZero2 0), WtModel.move6]
  refine IsPolar.g (fun y hy => ?_) g
  rw [matE, ((D.succH6 _ hy).coneMemNe hγ).1 _ (algNeZero2 0)]⟩
omit [GsGeo.IsDense W] in
/-- 将wtFilt值化为D.wtFilt γ e -/
theorem mvPE (he:LocU e) {c:ZMod p} (hc:c ≠ 0):D.wtFilt γ (fun ω => c*e ω) = D.wtFilt γ e := by
  obtain ⟨g, rfl⟩ := loc32 (liIffLin (ι := .refl ℕ) (algNeZero2 0)) he
  rw [← D.moveEqIndicator _ g hγ (algNeZero2 0), ← WtModel.smulEqSmulEq _ hγ hc, D.moveEqIndicator _ g hγ (smul_ne_zero hc (algNeZero2 0)), mulEqMvP]
  rfl
omit [GsGeo.IsDense W] in
/-- 证明wtFilt与数乘相容 -/
theorem smul (he:LocU e) (c:ℝ≥0):D.wtFilt (c • γ) e = c • D.wtFilt γ e := by
  obtain ⟨B, -, hB⟩ := D.natEqMap he
  rw [hB hγ, hB (hγ.smul c), B.smulEq hγ c (algNeZero2 0)]
section Two
include hγ'
omit [GsGeo.IsDense W] in
/-- 把D.wtFilt化为APF.RMA.box -/
theorem add (he:LocU e):D.wtFilt (γ+γ') e = (APF.RMA.box (D.wtFilt γ e) (D.wtFilt γ' e)) := by
  obtain ⟨B, -, hB⟩ := D.natEqMap he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.add13 hγ hγ' (algNeZero2 0)]
omit [GsGeo.IsDense W] in
/-- 将cPair展开为积分 -/
theorem lowE (he:LocU e):cPair (D.wtFilt γ e) (D.wtFilt γ' e) = ∫ μ, (γ μ*γ' μ:ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.natEqMap he
  rw [hB hγ, hB hγ', B.matEqInt hγ hγ' (algNeZero2 0), hm]
omit [GsGeo.IsDense W] in
/-- 改写得D.wtFilt γ e=D.wtFilt γ' e -/
theorem congr (he:LocU e) (h:γ =ᵐ[D.m] γ'):D.wtFilt γ e = D.wtFilt γ' e := by
  obtain ⟨B, hm, hB⟩ := D.natEqMap he
  rw [hB hγ, hB hγ', B.monoIcoEq hγ hγ' (hm ▸ h) (algNeZero2 0)]
omit hγ' in
omit [GsGeo.IsDense W] in
/-- 推出Le (D.wtFilt γ) (D.wtFilt γ) -/
private theorem indicatorE4:Le (D.wtFilt γ) (D.wtFilt γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := loc32 (finLI (ι := .refl ℕ) liZMod3) hE
  obtain ⟨rfl, rfl⟩:moveVar g (linearForm p (.refl ℕ) (APF.ResGeo.e p 0)) = E ∧ moveVar g (linearForm p (.refl ℕ) (APF.ResGeo.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne:APF.ResGeo.e p 0+APF.ResGeo.e p 1 ≠ 0 := fun h => by simpa [APF.ResGeo.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).add9 hγ liZMod3
  rwa [D.moveEqIndicator _ g hγ (algNeZero2 0), D.moveEqIndicator _ g hγ (algNeZero2 1), D.moveEqIndicator _ g hγ ne, fmEqSym] at this
omit [GsGeo.IsDense W] in
/-- 将box值化为D.wtFilt γ' e -/
private theorem indicator17 (he:LocU e) (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ γ' μ) :
    (APF.RMA.box (D.wtFilt γ e) (D.wtFilt (γ'-γ) e)) = D.wtFilt γ' e := by
  rw [← D.add hγ (hγ'.midFldGt hγ.1) he]
  exact D.congr (hγ.add (hγ'.midFldGt hγ.1)) hγ' he (D.evalAdj2.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
/-- 推出Le (D.wtFilt γ) (D.wtFilt γ') -/
theorem le (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ γ' μ):Le (D.wtFilt γ) (D.wtFilt γ') := by
  refine valIffComap.2 (iffIndepIff.2 fun E' hEImpl => ?_)
  rw [← D.indicator17 hγ hγ' hEImpl h]
  exact IndepDist.box (D.eqvRefl hγ) ((D.eqv γ hγ).evalEqU hEImpl) ((D.eqv _ (hγ'.midFldGt hγ.1)).evalEqU hEImpl)
    (iffIndepIff.1 (valIffComap.1 (D.indicatorE4 hγ)) E' hEImpl)
end Two
omit [GsGeo.IsDense W] in
/-- 将cPair展开为积分 -/
theorem eNNRealLeMetric (he:LocU e):cPair (entF W e) (D.wtFilt γ e) = ∫ μ, (γ μ:ℝ) ∂D.m := by
  simpa [D.one e he] using D.lowE constBase hγ he
omit hγ in
omit [GsGeo.IsDense W] in
/-- 将wtFilt值化为ϱ•entF W e -/
private theorem indicatorE18 (he:LocU e) (ϱ:ℝ≥0):D.wtFilt (fun _ => ϱ) e = ϱ • entF W e := by
  rw [← D.one e he, ← D.smul constBase he]
  exact congrArg (D.wtFilt · e) (funext fun _ => (mul_one ϱ).symm)
/-- 验证数乘满足Le -/
theorem succHG {ϱ:ℝ≥0} (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ ϱ):Le (D.wtFilt γ) fun e => ϱ • entF W e := fun E E' hE => by
  beta_reduce
  rw [← D.indicatorE18 (indepIff.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
omit [GsGeo.IsDense W] in
/-- 素幂滤过中有D.wtFilt 0 e=0 -/
theorem aevalIff (he:LocU e):D.wtFilt 0 e = 0 := (D.indicatorE18 he 0).trans (RMA.valEqZero3 _)
omit [GsGeo.IsDense W] in
/-- 构造IsFiniteMeasure所需见证 -/
theorem isFinEqReal:IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p:ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := liIffLin (ι := .refl ℕ) (algNeZero2 (p := p) 0)
  have mass := D.eNNRealLeMetric constBase he
  rw [D.one _ he, matEqPow, radiusentropy he.1, he.H, ZMod.card] at mass
  exact ⟨D.m_B (.refl ℕ) ▸ inferInstance, D.evalAdj2, by simpa using mass.symm⟩
omit [GsGeo.IsDense W] in
/-- 核对c•boxSum s u与数乘相等 -/
private theorem span3 {σ:Type} (s:Finset σ) (u:σ → W.M.F) (c:ℝ≥0) :
    c • boxSum s u = boxSum s fun α => c • u α := by
  unfold boxSum
  induction s.toList with
  | nil => exact RMA.valEqZero10 c
  | cons a l ih => exact (boxE c (u a) _).trans (congrArg _ ih)
omit [GsGeo.IsDense W] in
/-- 由同余性得boxSum s u=0 -/
private theorem spanEqZero3 {σ:Type} {s:Finset σ} {u:σ → W.M.F} (h: ∀ α ∈ s, u α = 0):boxSum s u = 0 := by
  rw [← RMA.valEqZero3 (boxSum s u), span3, boxSum, boxSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), RMA.valEqZero10])
omit [GsGeo.IsDense W] in
/-- 分类得boxSum Finset.univ u=u α -/
private theorem span9 {σ:Type} [Fintype σ] [DecidableEq σ] {u:σ → W.M.F} {α:σ} (h: ∀ β ≠ α, u β = 0) :
    boxSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), span4 (smulBoxGe (u α) 0) (Finset.notMem_erase α _),
    spanEqZero3 fun β hβ => h β (Finset.ne_of_mem_erase hβ), boxEqTop]
  intro β _
  by_cases hβ:β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩
omit [GsGeo.IsDense W] in
/-- 验证条件集满足BoxSum -/
private theorem constSmulEq (he:LocU e):BoxSum {x | ∃ γ, IsBddWt p γ ∧ x = D.wtFilt γ e} where
  zero := ⟨0, .const 0, (D.aevalIff he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
omit [GsGeo.IsDense W] in
/-- 证明cPair保持加法 -/
private theorem mat173 (he:LocU e) {γ₀ γ γ'} (linkA2:IsBddWt p γ₀) (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') :
    cPair (D.wtFilt γ₀ e) (D.wtFilt (γ+γ') e) = cPair (D.wtFilt γ₀ e) (D.wtFilt γ e)+cPair (D.wtFilt γ₀ e) (D.wtFilt γ' e) := by
  obtain ⟨B, -, hB⟩ := D.natEqMap he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatE (fun _:Unit => APF.ResGeo.e p 0) (fun _ => coordFn p 0)
    (fun _ => (finsuppEqNe 0).cofiniteEqTopCofinite fun h => by simpa [coordFn] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [APF.ResGeo.e, coordFn]
  rw [D.add hγ hγ' he, hB linkA2, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () linkA2).1
/-- 选取𝒦满足SmulInfixl -/
theorem flat {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod p} (hE:LocU fun ω α => E α ω) :
    ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ (∀ γ α, IsBddWt p γ → D.wtFilt γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsPolar x ∧ StabFix (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ:σ → ℝ → ℝ≥0, (∀ α, IsBddWt p (γ α)) ∧ x = boxSum Finset.univ fun α => D.wtFilt (γ α) (E α) := by
  obtain ⟨valE2, indep⟩ := iffIndep.1 hE
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hE.1
  have prod := fun (γ γ':σ → ℝ → ℝ≥0) (hγ: ∀ α, IsBddWt p (γ α)) (hγ': ∀ α, IsBddWt p (γ' α)) =>
    matCondEqDist indep hZImpl.symm (fun α => D.constSmulEq (valE2 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.eqvRefl hγ).isCentered _ (valE2 α), (D.eqv γ hγ).evalEqU (valE2 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (smMatCl Z).1.zero (smMatCl Z).1.zero
  simp only [boxEqTop, matEqZero2, add_zero] at prod
  have box: ∀ γ γ':σ → ℝ → ℝ≥0, (∀ α, IsBddWt p (γ α)) → (∀ α, IsBddWt p (γ' α)) →
      (APF.RMA.box (boxSum Finset.univ fun α => D.wtFilt (γ α) (E α)) (boxSum Finset.univ fun α => D.wtFilt (γ' α) (E α))) =
        boxSum Finset.univ fun α => D.wtFilt (γ α+γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (valE2 _)]
  refine ⟨{x | ∃ γ:σ → ℝ → ℝ≥0, (∀ α, IsBddWt p (γ α)) ∧ x = boxSum Finset.univ fun α => D.wtFilt (γ α) (E α)}, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (spanEqZero3 fun α _ => D.aevalIff (valE2 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [span3, D.smul (hγ _) (valE2 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, linkA2, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ linkA2 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ linkA2 hγ).2.2.1,
      (prod γ₀ γ' linkA2 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.mat173 (valE2 α) (linkA2 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ:β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [span9 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.aevalIff (valE2 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (smMatCl _).1.spanA fun α _ =>
      ((D.eqv _ (hγ α)).evalEqU (valE2 α)).mono fun _ _ h => congrFun h α⟩
/-- 把B.H γ φ化为APF.RMA.box -/
private theorem diteEqLeftConstEq {M:FMS.{0} (PFC p)} (B:WtModel p M) {γ} (hγ:IsBddWt p γ) {ϱ:ℝ≥0}
    (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ ≤ ϱ) {d:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hd:φ d = 1) :
    B.H γ φ = (APF.RMA.box (ϱ • B.H 1 φ) (B.F ((fun _ => ϱ)-γ) d)) := by
  have sumSm2 := (IsBddWt.const (p := p) ϱ).midFldGt hγ.1
  have sum := hγ.add sumSm2
  have all := (constBase (p := p)).smul ϱ
  have ae:γ+((fun _ => ϱ)-γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1:ℝ) p from B.icoEqZero).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr:B.H (ϱ • 1) φ = B.H (γ+((fun _ => ϱ)-γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [intIoi, ← matEqPow, ← matEqPow, B.matEqInt3 all all hφ, B.matEqInt3 sum sum hφ, B.matEqInt3 all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b:ℝ≥0 => (a*b:ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b:ℝ≥0 => ((ϱ • (1:ℝ → ℝ≥0)) μ*b:ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatE (fun _:Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have topA:(APF.RMA.box (B.F _ d) (B.H _ φ)) = 0 := B.topA sumSm2 hφ (hd ▸ one_ne_zero)
  rw [← B.smulTopEq constBase ϱ hφ, congr, B.add121 hγ sumSm2 hφ,
    flat.elimA (mem _ () hγ).2 (mem _ () sumSm2).2 (mem _ () sumSm2).1, boxMidEqL (B.H _ φ) (B.F _ d), topA,
    boxEqTop]
omit [W.IsDense] in
/-- 推出∃d,IsSuppBelow p n d∧φ d=1 -/
private theorem isIntNe2 {n:ℕ} {φ:FpDual p} (hn:LowS (Finset.range n) φ) (h₀:φ ≠ 0) :
    ∃ d, IsSuppBelow p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩: ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => valEqZero129 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]
omit [W.IsDense] in
/-- 逐项，将entF化为积 -/
private theorem zEqSum3 {n:ℕ} {E:Fin n → MSS → ZMod p} (φ:FpDual p)
    {Z:MSS → hyp (Finset.range n) φ → ZMod p} (hZImpl: ∀ ω d, Z ω d = ∑ α:Fin n, d.1 α*E α ω):entF W Z =
      entF W fun ω (d:{d:Fin n → ZMod p // ∑ α, d α*φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α*E α ω := by
  have apply: ∀ d, IsSuppBelow p n d → φ d = ∑ α:Fin n, d α*φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine leBdEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [hZImpl, hZImpl]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val: ∀ α:Fin n, inlE Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [inlE, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have hInlEqRange:IsSuppBelow p n (inlE Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [inlE, Fintype.linearCombination_apply, fun α:Fin n => (α.2.trans_le h).ne]))
    simpa only [hZImpl, val] using congrFun h ⟨_, hInlEqRange, by simpa only [apply _ hInlEqRange, val] using a.2⟩
/-- 选取B满足IsPolar -/
theorem srNe {n:ℕ} {B:InrD} {E:Fin n → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
    (hB:B.Is fun ω α => E α ω): ∃ B':WtModel p W.M, B'.m = D.m ∧
      (∀ γ (d:FpSpace p), IsBddWt p γ → d ≠ 0 → IsSuppBelow p n d → B'.F γ d = D.wtFilt γ fun ω => ∑ α:Fin n, d α*E α ω) ∧
      (∀ φ:FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        (APF.RMA.box (entF W (fun ω (d:{d:Fin n → ZMod p // ∑ α, d α*φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α*E α ω)) (B.exAlgClos W))) ∧
      ∀ γ (φ:FpDual p), IsBddWt p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        IsPolar (B'.H γ φ) ∧ B.sr3 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := isUnitLeMul (W := W) (.refl ℕ) hE hB
  have hF: ∀ γ (d:FpSpace p), IsBddWt p γ → d ≠ 0 → IsSuppBelow p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.wtFilt γ fun ω => ∑ α:Fin n, d α*E α ω := fun γ d hγ hd hn => by
    rw [D.moveEqIndicator _ g hγ hd, hg d hn]
  have hH: ∀ φ:FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      (APF.RMA.box (entF W (fun ω (d:{d:Fin n → ZMod p // ∑ α, d α*φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α*E α ω)) (B.exAlgClos W)) := fun φ hn h₀ => by
    rw [WtModel.move9, D.range17 h₀ (finsuppEqZero.2 hn), fmEqLoc, neg]
    exact congrArg (fun t => APF.RMA.box t _) (zEqSum3 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.m_B _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [WtModel.move9]
    refine IsPolar.g (fun y hy => ?_) g
    rw [matE, ((D.succH6 _ hy).coneMemNe hγ).2.1 φ ((finsuppEqZero.2 hn).cofiniteEqTopCofinite h₀)]
  · obtain ⟨ϱ, hLamBd3⟩ := hγ.2
    obtain ⟨d, hInlEqRange, hd⟩ := isIntNe2 (finsuppEqZero.2 hn) h₀
    have d₀:d ≠ 0 := fun h => by simp [h] at hd
    have sumSm2 := (IsBddWt.const (p := p) ϱ).midFldGt hγ.1
    have on: ∀ {Γ:Type} {Z:MSS → Γ}, DetBy Z (fun ω α => E α ω) → B.SetoidKer Z := fun h =>
      hB.ge.trans (setoidBd2 h)
    have sum: ∀ {ω ω':MSS} (a:Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α*E α ω = ∑ α, a α*E α ω' := fun a h => by simp only [congrFun h _]
    rw [diteEqLeftConstEq _ hγ (fun μ hμ => hLamBd3 ⟨μ, hμ, rfl⟩) ((finsuppEqZero.2 hn).cofiniteEqTopCofinite h₀) hd, hH φ hn h₀, hF _ d sumSm2 d₀ hInlEqRange]
    refine (subrIsCl B).1.box _ ((subrIsCl B).1.smul ϱ _ ((subrIsCl B).1.box _ ?_ _ B.srTop.2)) _ ?_
    · exact (smMat3 (hE.1.rootConjecture fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ sumSm2).evalEqU (hg d hInlEqRange ▸ (liIffLin d₀).locA g)).on (on fun _ _ h => sum _ h)
omit [W.IsDense] in
/-- 归纳，把linearForm化为oneMod -/
private theorem oneRecEq (ι:ℕ ↪ ℕ) (d d':FpSpace p) (v:OnePoint (ZMod p)) :
    linearForm p ι (oneMod9 p d d' v) = oneMod (linearForm p ι d) (linearForm p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [oneMod9, oneMod, fmEqSym, mulEqMvP, ZMod.natCast_zmod_val]
omit [W.IsDense] in
/-- 对v归纳证oneMod9非零 -/
private theorem finsuppNeZero (v:OnePoint (ZMod p)):oneMod9 p (APF.ResGeo.e p 0) (APF.ResGeo.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact algNeZero2 1
  | coe s => exact fun h => by simpa [oneMod9, APF.ResGeo.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
/-- 化简验证SameLaw -/
private theorem extIffHE {Γ Δ:Type} [Fintype Γ] {E E':MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (hEImpl:LocU E')
    (h:Indep E Z) (h':Indep E' Z):SameLaw (pairV E Z) (pairV E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, hEImpl.2]
/-- 对v归纳证fibZMod与box换序 -/
theorem indicatorIdL {Δ:Type} {Z:MSS → Δ} (he:LocU (pairV e e')) (hZImpl:Indep (pairV e e') Z) {γ} (hγ:IsBddWt p γ)
    (N:Finset (OnePoint (ZMod p))) (y:OnePoint (ZMod p) → W.M.F) (hy: ∀ v ∈ N, StabFix Z (y v)) (s) :
    fibZMod p N (fun v => (APF.RMA.box (D.wtFilt γ (oneMod e e' v)) (y v))) s =
      (APF.RMA.box (fibZMod p N (fun v => D.wtFilt γ (oneMod e e' v)) s) (fibZMod p N y s)) := by
  obtain ⟨I, hI⟩ := hZImpl.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (iNotMem3 (p := p) (.refl ℕ) I)
  let ι:ℕ ↪ ℕ := addRightEmbedding k
  have signE: ∀ l, coordIdx p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have valE2 := finLI (ι := ι) (liZMod3 (p := p))
  have dep:DependsOn (pairV (linearForm p ι (APF.ResGeo.e p 0)) (linearForm p ι (APF.ResGeo.e p 1))) (cardLeMul p ι {0, 1}:Set MAI) :=
    fun _ _ h => Prod.ext (dependsOn8 (Finsupp.support_single_subset.trans (by simp)) h)
      (dependsOn8 (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (valE2.1.evalEqZero ⟨I, hI⟩) (he.1.evalEqZero ⟨I, hI⟩)
    (extIffHE valE2 he (indepA dep hI (disjoint9 fun l _ => signE l)) hZImpl)
  obtain ⟨rfl, rfl, fix⟩:moveVar g (linearForm p ι (APF.ResGeo.e p 0)) = e ∧ moveVar g (linearForm p ι (APF.ResGeo.e p 1)) = e' ∧ moveVar g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line: ∀ v, g • (D.B ι).F γ (oneMod9 p (APF.ResGeo.e p 0) (APF.ResGeo.e p 1) v) =
      D.wtFilt γ (oneMod (moveVar g (linearForm p ι (APF.ResGeo.e p 0))) (moveVar g (linearForm p ι (APF.ResGeo.e p 1))) v) := fun v => by
    rw [← WtModel.move6, D.moveEqIndicator ι g hγ (finsuppNeZero v), oneRecEq]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).indicatorIdL liZMod3 hγ N y (fun v hvAux => D.succ8 signE ((hy v hvAux).renamingZ hI)) s).1
  simp only [isoWithEq, actSmGt, line] at this
  rwa [DupIsDns.memInvFunEq (N := N) (fun v hvAux => hy v hvAux g fix), DupIsDns.memInvFunEq (N := N) fun v hvAux => congrArg (APF.RMA.box _) (hy v hvAux g fix)] at this
end DigMod
end APF.ResGeo
end
end

/- P.M88062 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
open RMA
variable {p:ℕ} [hp:Fact p.Prime] {i:ℕ} {u u':ℕ ↪ ℕ}
/-- 通过refl构造all -/
abbrev all:ℕ ↪ ℕ := Function.Embedding.refl ℕ
/-- 取值为stabRenaming p all g -/
def suppAlg (g:evGL p):MixRen := stabRenaming p all g
/-- 把moveVar化为linearForm -/
theorem locEqAll (g:evGL p) (d:FpSpace p):moveVar (suppAlg g) (linearForm p all d) = linearForm p all (g.1 d) :=
  matZModE2 all hp.out.two_le g d
/-- 改写证d属于张成空间 -/
theorem dMemSm {d:FpSpace p} (h:IsSuppBelow p i d):d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have:d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
/-- 按定义得IsSuppBelow p i (g.1 d) -/
theorem zModSm {g:evGL p} (hg:stabGL.ActsBelow (R := ZMod p) g i) {d:FpSpace p} (h:IsSuppBelow p i d):IsSuppBelow p i (g.1 d) := by
  have:Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (dMemSm h)
/-- SuppMonomial含σ及fin -/
structure SuppMonomial (i:ℕ) (u u':ℕ ↪ ℕ) where
  σ:Equiv.Perm ℕ
  fin: ∀ᶠ n in atTop, σ n = n
  eq: ∀ m < i, σ (u m) = u' m
/-- 对i归纳证SuppMonomial非空 -/
theorem SuppMonomial.nonempPushforward (i:ℕ) (u u':ℕ ↪ ℕ):Nonempty (SuppMonomial i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i)*c.σ, (c.fin.and (equivEqN (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
/-- 取exCastSubmat为sgZMod18 c.σ c.fin -/
def SuppMonomial.exCastSubmat (c:SuppMonomial i u u') (p:ℕ) [Fact p.Prime]:evGL p := sgZMod18 c.σ c.fin
/-- 验证sgModEq -/
theorem SuppMonomial.sgModEq (c:SuppMonomial i u u') (n:ℕ):(c.exCastSubmat p).1 (e p n) = e p (c.σ n) := sgZMod9 _ _ n
/-- 由sgModEq推得zMod102 -/
theorem SuppMonomial.zMod102 (c:SuppMonomial i u u') {d:FpSpace p} (h:IsSuppBelow p i d):(c.exCastSubmat p).1 (zMod14 u d) = zMod14 u' d :=
  LinearMap.eqOn_span' (f := (c.exCastSubmat p).1.toLinearMap ∘ₗ zMod14 u) (g := zMod14 u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.sgModEq, c.eq m hm]) (dMemSm h)
/-- 分类得finsuppDom u φ (e p n)=0 -/
theorem valEqZero430 {φ:FpDual p} (h: ∀ l, i ≤ l → φ (e p l) = 0) {n:ℕ} (hn: ∀ m < i, u m ≠ n) :
    finsuppDom u φ (e p n) = 0 := by
  by_cases h':n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← zMod10, zMod18, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact valEqZero183 φ h'
/-- 把toLinOnePt化为finsuppDom -/
theorem SuppMonomial.surjUsiEq (c:SuppMonomial i u u') {φ:FpDual p} (h: ∀ l, i ≤ l → φ (e p l) = 0) :
    toLinOnePt (c.exCastSubmat p) (finsuppDom u φ) = finsuppDom u' φ := inlEqZero fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have:toLinOnePt (c.exCastSubmat p) (finsuppDom u φ) (e p (c.σ n)) = finsuppDom u φ (e p n) := by simp [← c.sgModEq]
  rw [this]
  by_cases hn: ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← zMod10, ← zMod10, zMod18, zMod18]
  · rw [valEqZero430 h (by simpa using hn), valEqZero430 h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)
omit hp in
/-- 由同余性证coordIdx p为单射 -/
theorem injGt2:Function.Injective (coordIdx p) := fun _ _ e => congrArg Prod.snd e
/-- 用量化式刻画coordPart -/
theorem valIffCoord (S:Finset ℕ) (ω ω':MSS) :
    coordPart (S.image (coordIdx p)) ω ω' ↔ ∀ l ∈ S, coordVar p l ω = coordVar p l ω' := by
  rw [ElimH.valBdIff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have:Setoid.ker (coordVar p l) = coordPart {coordIdx p l} := coordAuxL hp.out.two_le l
  rw [← Setoid.ker_def, this, ElimH.valBdIff]
  simp
/-- 用外延性，把move化为coordPart -/
theorem SuppMonomial.valBdE (c:SuppMonomial i u u') (S:Finset ℕ) :
    (coordPart (S.image (coordIdx p))).move (suppAlg (c.exCastSubmat p)).1 = coordPart ((S.image c.σ).image (coordIdx p)) := by
  have coord: ∀ l ω, coordVar p l ((suppAlg (c.exCastSubmat p)).1.symm ω) = coordVar p (c.σ l) ω := fun l ω => by
    have := congrFun (locEqAll (c.exCastSubmat p) (e p l)) ω
    rwa [c.sgModEq, e, e, finsuppEqCoord, finsuppEqCoord] at this
  ext ω ω'
  simp only [ElimH.elimInrIff, valIffCoord, Finset.forall_mem_image, coord]
/-- 把move化为outsidePartL -/
theorem SuppMonomial.im2 (c:SuppMonomial i u u') (S:Finset ℕ) :
    (outsidePartL (S.image (coordIdx p))).move (suppAlg (c.exCastSubmat p)).1 = outsidePartL ((S.image c.σ).image (coordIdx p)) := by
  obtain ⟨n, hn, hS⟩ := ((stabGL.atTopSg (R := ZMod p) (c.exCastSubmat p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have suppAlg:Renaming (suppAlg (c.exCastSubmat p)).1 ((Finset.range n).image (coordIdx p)) := renamingMod all hp.out.two_le hn
  have keep:(Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.sgModEq] at this
    exact this (by simp [e])
  have split: ∀ S ⊆ Finset.range n, outsidePartL (S.image (coordIdx p)) =
      coordPart ((Finset.range n \ S).image (coordIdx p)) ⊓ outsidePartL ((Finset.range n).image (coordIdx p)) := fun S hS => by
    rw [← valBdE20, ← Finset.image_sdiff _ _ injGt2, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), SampPart.move7, suppAlg.valBdE.2, c.valBdE,
    Finset.image_sdiff _ _ c.σ.injective, keep]
/-- 由image_image推得move -/
theorem SuppMonomial.move (c:SuppMonomial i u u'):(coordPart (coordIndices p u i)).move (suppAlg (c.exCastSubmat p)).1 = coordPart (coordIndices p u' i) ∧
    (outsidePartL (coordIndices p u i)).move (suppAlg (c.exCastSubmat p)).1 = outsidePartL (coordIndices p u' i) := by
  have evalNe: ∀ u:ℕ ↪ ℕ, coordIndices p u i = ((Finset.range i).image u).image (coordIdx p) := fun u => by
    rw [Finset.image_image]; rfl
  have:((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [evalNe, evalNe, ← this]
  exact ⟨c.valBdE _, c.im2 _⟩
omit hp in
/-- 按定义证明disjointA -/
theorem disjointA (h:Disjoint (Set.range u) (Set.range u')):Disjoint (coordIndices p u i) (coordIndices p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', injGt2 e⟩
/-- 推出LocU (linearForm p ι d) -/
theorem liIffLin (ι:ℕ ↪ ℕ) {d:FpSpace p} (hd:d ≠ 0):LocU (linearForm p ι d) :=
  (signFinGt ι (fun _:Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (uniqueSymmApply (Equiv.funUnique Unit _))
/-- 逐点验证DependsOn -/
theorem dependsMod2 (ι:ℕ ↪ ℕ) (φ:FpDual p):DependsOn (kerValues ι i φ) (coordIndices p ι i:Set MAI) :=
  fun _ _ h => funext fun d => dependsIm ι d.2.1 h
/-- 逐点，把W.F化为APF.RMA.box -/
theorem smCondId2 {K:Type} [Field K] {W:GsGeo K} {Y:SampPart MAI} {I:Finset MAI} (h:Y.IsSuppOn I) :
    W.F (.negStep Y I) = (APF.RMA.box (W.F (.F Y)) (negFil W I)) := by
  have on := PathP.smCond2 h
  have lift:(PathP.negStep Y I).lift ((1:ℝ≥0):ℝ) I = .F Y := by
    funext t
    simp only [PathP.lift, PathP.restrict, PathP.negStep, PathP.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn:n ∈ I
      exacts [ElimH.valBdIff.1 e.1 n hn, ElimH.iffElim.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have opTgt:coordPart I a fun n => if n ∈ I then a n else b n := ElimH.valBdIff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ outsidePartL I ⊔ coordPart I).trans' (le_sup_right (a := Y ⊓ outsidePartL I) opTgt) (le_sup_left (b := coordPart I)
        ⟨Y.trans' (Y.symm' (h opTgt)) e, ElimH.iffElim.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have comapBdL := W.valBd40 on (PathP.evalIff6 (I := ∅)) (Finset.disjoint_empty_right I)
  rw [PathP.aevalIffEqX, (W.valBd30 I).sEqStep] at comapBdL
  rw [← lift, W.lift 1 I _ on, one_smul, boxMidEqL (W.F (.F _))]
  exact (BindD.equivEqZero (W.valBd30 I) comapBdL).symm
variable {W:ResGG p} (D:DigMod W)
/-- 把F化为entF -/
theorem allE {d:FpSpace p} (hd:d ≠ 0):(D.B all).F 1 d = entF W (linearForm p all d) :=
  (D.link all 1 d (IsBddWt.const 1) hd).trans (D.one _ (liIffLin all hd))
/-- 把数乘化为F -/
theorem all3 (g:evGL p) {d:FpSpace p} (hd:d ≠ 0):suppAlg g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [allE D hd, allE D (by simpa using hd), locE _ (liIffLin all hd).1, locEqAll]
/-- 逐点，把数乘化为H -/
theorem all2 (g:evGL p) {φ:FpDual p} (hφ:NZFS p φ) :
    suppAlg g • (D.B all).H 1 φ = (D.B all).H 1 (toLinOnePt g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((stabGL.atTopSg (R := ZMod p) g).and (stabGL.atTopSg (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.toLinOnePt g).2))).exists
  have suppAlg:Renaming (suppAlg g).1 (coordIndices p all n) := renamingMod all hp.out.two_le hg
  have neg:DisjointLeftFact.suppAlg g • negFil W (coordIndices p all n) = negFil W (coordIndices p all n) :=
    (InrD.subBackEq (B := ⟨_, _⟩) (B' := .cardLeMul _) suppAlg.valBdE.2).trans (one_smul _ _)
  have val: ∀ ω d, moveVar (DisjointLeftFact.suppAlg g) (kerValues all n φ) ω d = linearForm p all (g.1 d) ω := fun ω d =>
    congrFun (locEqAll g d) ω
  rw [D.H_one all φ n h₁ hφ.1, D.H_one all _ n h₂ (hφ.toLinOnePt g).1, isoWithEq, neg, locE _ ⟨_, dependsMod2 all φ⟩]
  refine congrArg (fun t => APF.RMA.box t _) ?_
  refine leBdEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_
  · rw [val, val]
    exact congrFun h ⟨g.1 d, zModSm hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, zModSm hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this
/-- 要求FilterEv含filterLoc及carry -/
structure FilterEv (i:ℕ) (y:(ℕ ↪ ℕ) → W.M.F):Prop where
  filterLoc: ∃ x:PathP MAI, x.IsFilOn (coordIndices p all i) ∧ W.F x = y all
  carry: ∀ u u' (c:SuppMonomial i u u'), suppAlg (c.exCastSubmat p) • y u = y u'
/-- 选取x满足x.IsFilOn -/
theorem FilterEv.rangeIm2 {y:(ℕ ↪ ℕ) → W.M.F} (h:FilterEv i y) (u:ℕ ↪ ℕ) :
    ∃ x:PathP MAI, x.IsFilOn (coordIndices p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.filterLoc
  obtain ⟨c⟩ := SuppMonomial.nonempPushforward i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← move2 _ ⟨_, on⟩, hx, h.carry]⟩
/-- 改写证明allGt2 -/
theorem allGt2 {d:FpSpace p} (hd:d ≠ 0): ∀ᶠ i in atTop, FilterEv i fun u => (D.B all).F 1 (zMod14 u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, PathP.zeroLeOneMove (dependsIffInr.1 (dependsIm all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show zMod14 all d = d from Finsupp.mapDomain_id, allE D hd, entF]
  · rw [all3 D _ (zNeZero5 hd), c.zMod102 hi]
/-- 由同余性证明allGt -/
theorem allGt {φ:FpDual p} (hφ:NZFS p φ): ∀ᶠ i in atTop, FilterEv i fun u => (D.B all).H 1 (finsuppDom u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, PathP.smCond2 (dependsIffInr.1 (dependsMod2 all φ)), ?_⟩, fun u u' c => ?_⟩
  · have:finsuppDom all φ = φ := inlEqZero fun n => (congrArg _ (zMod10 all n).symm).trans (zMod18 all φ _)
    rw [this, D.H_one all φ i hi hφ.1, smCondId2 (dependsIffInr.1 (dependsMod2 all φ)), entF]
  · rw [all2 D _ (hφ.finsuppDom u), c.surjUsiEq hi]
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M57083 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.DisjointLeftFact
open RMA
section Graph
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- 用秩定义smsSub17 -/
def smsSub17 {ρ κ:Type} [Fintype ρ] (v:Matrix ρ κ K) (y:κ → M.F) (a:κ → ℝ):ℝ :=
  FMS.rank (M := M) (⨆ i, SMS.Sub.colImage (fun r => v r i) ((y i).step (a i)))
/-- 逐点证使FMS.mapF与z.1相等 -/
theorem exSub2 (R:Set (M.F × N.F)) (h0:(0, 0) ∈ R)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ K) (z:κ → M.F × N.F) (a:κ → ℝ), (∀ i, z i ∈ R) →
      smsSub17 v (fun i => (z i).1) a = smsSub17 v (fun i => (z i).2) a) :
    ∃ (M₀:FMS.{0} K) (φ:M₀.toSMS.Hom M.toSMS) (ψ:M₀.toSMS.Hom N.toSMS)
      (hφ: ∀ S:M₀.Sub Unit, FMS.rank (M := M) (φ.app Unit S) = FMS.rank S)
      (hψ: ∀ S:M₀.Sub Unit, FMS.rank (M := N) (ψ.app Unit S) = FMS.rank S),
      ∀ z ∈ R, ∃ x, FMS.mapF φ hφ x = z.1 ∧ FMS.mapF ψ hψ x = z.2 := by
  let tag:Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰:Set (M.Sub Unit) := Set.range fun j:R × ℝ => j.1.1.1.step j.2
  have mem: ∀ j:R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.gen3 𝒰).app Unit) := fun j =>
    (M.rangeIff4 𝒰).2 (M.aMem11 𝒰 (.gen ⟨j, rfl⟩))
  have inj := FMS.appInj (ι := Unit) _ (M.genApp 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, hSm17, hψ⟩ := FMS.toRingEqMap (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (L2F.constEqTop2 le_rfl))) (L2F.constEqTop2 le_rfl)
    (fun ι _ => FMS.genEqUniv (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.genApp 𝒰, FMS.app14]
      simp only [SMS.Hom.app6, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.gen3 𝒰, ψ, M.genApp 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FMS.coneEqY _ (M.genApp 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, L2F.ext (funext fun a => ?_)⟩
  have:x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [FMS.coneEqApp, this]
  exact hSm17 (some (⟨z, hz⟩, a))
end Graph
/-- 验证值域满足SmulCone -/
theorem rangeGt3 {p:ℕ} [Fact p.Prime] {M₀ M N:FMS.{0} (PFC p)} (φ:M₀.toSMS.Hom M.toSMS)
    (ψ:M₀.toSMS.Hom N.toSMS) (hφ) (hψ):SmulCone (Set.range fun x => (FMS.mapF φ hφ x, FMS.mapF ψ hψ x)) where
  zero := ⟨0, Prod.ext (coneEqZero φ hφ) (coneEqZero ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (cone2 φ hφ c x) (cone2 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨(APF.RMA.box x y), Prod.ext (coneE φ hφ x y) (coneE ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (isoCone2 φ hφ).dist_eq, (isoCone2 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node: ∀ v ∈ C.map (ptEmb p), Function.invFun (ptEmb (K := PFC p) p) v ∈ C := fun v hvAux => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
      rwa [Function.leftInverse_invFun (ptEmb p).injective]
    refine ⟨fibZMod p C x s, Prod.ext ?_ ?_⟩
    · exact (appRange p _ _ _ φ hφ).symm.trans (rangeOnePtEq p _ _ _ _ fun v hvAux => congrArg Prod.fst (hx _ (node v hvAux)))
    · exact (appRange p _ _ _ ψ hψ).symm.trans (rangeOnePtEq p _ _ _ _ fun v hvAux => congrArg Prod.snd (hx _ (node v hvAux)))
section Power
variable {K:Type} [Field K] {W:GsGeo K}
/-- 对l归纳，把W.F化为boxSum -/
theorem span86 {J:Type} (s:Finset J) (x:J → PathP MAI) (A:J → Finset MAI) (h: ∀ j, (x j).IsFilOn (A j))
    (hd:Pairwise fun i j => Disjoint (A i) (A j)):W.F (PathP.mprA s x) = boxSum s fun j => W.F (x j) := by
  classical
  have list: ∀ l:List J, l.Nodup →
      W.F (PathP.mprA l.toFinset x) = (l.map fun j => W.F (x j)).foldr APF.RMA.box 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, PathP.emptyEqEvalIff, W.valEqZero25]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, PathP.insertE, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (PathP.biUnionA _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, boxSum] using list _ s.nodup_toList
/-- 归纳得PathP.mprA Finset.univ x=x j -/
theorem finsupp7 {J:Type} [Fintype J] [DecidableEq J] (j:J) {x:J → PathP MAI}
    (h: ∀ i ≠ j, x i = PathP.zero):PathP.mprA Finset.univ x = x j := by
  have zero: ∀ s:Finset J, j ∉ s → PathP.mprA s x = PathP.zero := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact PathP.emptyEqEvalIff x
    | insert i s _ ih =>
      rw [PathP.insertE, ih fun h' => hs (Finset.mem_insert_of_mem h'), PathP.aevalIffEqX]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), PathP.insertE, zero _ (Finset.notMem_erase _ _), PathP.aevalIffEqX]
/-- 将W.F化为数乘 -/
theorem updateEqNNReal {m:ℕ} (c:BlockCopies m) (j:Fin m) {x:PathP MAI} (hx:x.IsFilOn (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • boxSum Finset.univ fun k => c.g j k • W.F x := by
  have pos: ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on: ∀ k, (x.move (c.g j k).1).IsFilOn (c.I' j k) := fun k => hx.move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have disjointSpan:Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale:1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹:ℝ≥0) := by simp
  rw [BlockCopies.pow, PathP.ofFnEqUniv, finsupp7 j fun i hi => ?_, Function.update_self, PathP.ofFnEqUniv, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, PathP.biUnionA _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disjointSpan ne⟩,
    span86 _ _ _ on disjointSpan]
  · exact congrArg _ (spanE fun k _ => (move2 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, PathP.evalIff2]
    rw [PathP.ofFnEqUniv, finsupp7 ⟨0, c.pos i⟩ fun _ _ => rfl, PathP.evalIffE6 (pos i)]
/-- 比较smsSub17第2个输入 -/
theorem equivCardGt {σ:Type} [Fintype σ] {I:σ → Finset MAI} (disjointSpan:Pairwise fun α β => Disjoint (I α) (I β))
    {q:σ → ℕ} (pos: ∀ α, 0 < q α) {g: ∀ α, Fin (q α) → MixRen} {I': ∀ α, Fin (q α) → Finset MAI}
    (atTopAlgebraMap: ∀ α k, (coordPart (I α)).move (g α k).1 = coordPart (I' α k) ∧ (outsidePartL (I α)).move (g α k).1 = outsidePartL (I' α k))
    (hPairwiseGtDisjoint:Pairwise fun a b:Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ K) (z:κ → W.M.F × W.M.F) (a:κ → ℝ)
    (hz: ∀ i, z i = (0, 0) ∨ ∃ α x, PathP.IsFilOn x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun k => g α k • W.F x)) :
    smsSub17 v (fun i => (z i).1) a = smsSub17 v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c:BlockCopies (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjointSpan (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (atTopAlgebraMap _ k).1, fun j k => (atTopAlgebraMap _ k).2,
    fun _ _ ne => hPairwiseGtDisjoint (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have filterLoc: ∀ i, ∃ x:Fin (Fintype.card σ) → PathP MAI, (∀ j, (x j).IsFilOn (c.I j)) ∧
      (z i).1 = W.F (PathP.listSum (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero, fun _ => PathP.evalIff6, by rw [c.evalIff4.2, W.valEqZero25], by rw [c.evalIff4.1, W.valEqZero25]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero) j x, fun j' => ?_, ?_, (updateEqNNReal c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact PathP.evalIff6
    · rw [PathP.ofFnEqUniv, finsupp7 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using filterLoc
  simp only [smsSub17, h₁, h₂]
  exact (W.power c v x a on).symm
end Power
end APF.ResGeo.DisjointLeftFact
end
end

/- P.M63947 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X I J P G:Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F:TensVal P) (w:J → G) {T:(V → X) → ℚ} (u:V) (c:X → I) (y:V → P) (p:P)
omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
/-- 化简证sMul T u c非零 -/
theorem valNeZero256 (h0:T ≠ 0):sMul T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [sMul] using hx
/-- 反证时用F.val控制基数 -/
theorem elimLePoly [Nonempty J] (A:J → Finset I)
    (hinj: ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s:ℝ}
    (h: ∀ j, sMul (mvPIffMat (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (labT (sMul (mvPIffMat (A j) T u c) u c) (elim20 p y))) :
    s+F.g (elim20 p y)*Real.log (Fintype.card J) ≤ F.val (labT (residualPow w T u c) (elim27 p p y)) := by
  have chain := F.differentialEqEval (X := fun _ => X × I) (fun j => sMul (mvPIffMat (A j) T u c) u c) (elim20 p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg:(F.g fun v:(univ:Finset (Option V)) => elim20 p y v) = F.g (elim20 p y) :=
    F.leLogEq (by ext b; simp)
  have hy:elim27 p p y = elim20 p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.valNonnegNeIffLe (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod:(∏ v:V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0:ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ hvAux => by simp [hvAux]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, residualPow, sMul, mvPIffMat, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi:c (z (some u)).1.1 = (z none).1.2
  · by_cases hj:(z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]
/-- 验证差满足sMul -/
theorem polyNe4 [Nonempty I] [MulAction.IsPretransitive G I] (hG:MatAlg G T u c) (h0:T ≠ 0) {A:Finset I}
    (hA:2 * #Aᶜ ≤ Fintype.card I) {R:ℕ} (hR:Fintype.card I < 2^R) (y':Option V → P) :
    sMul (mvPIffMat A T u c) u c ≠ 0 ∧ F.val (labT (sMul T u c) y')-F.g y'*Real.log R ≤
      F.val (labT (sMul (mvPIffMat A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := spaceNeZero G hA hR
  choose r hT hc using hG
  let part (k:Fin R) := sMul (mvPIffMat {i | κ i = k} T u c) u c
  have hsum: ∑ k, part k = sMul T u c := by
    ext z
    simp only [part, sMul, mvPIffMat, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres: ∀ k, RatTens (part k) (sMul (mvPIffMat A T u c) u c) := by
    intro k
    refine RatTens.midFldGt (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod:(∏ v:V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0:ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ hvAux => by simp [hvAux]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, sMul, mvPIffMat, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk:κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have hNeA: ∑ k, part k ≠ 0 := hsum ▸ valNeZero256 u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hNeA
  refine ⟨(hres k).lamNeZero hk, ?_⟩
  have := F.infLeHt part y' (fun k _ => F.rkBd (hres k) y') hNeA
  rw [hsum, Fintype.card_fin] at this
  linarith
end APF.FlatR.IsPretransitiveSegment
end
end
