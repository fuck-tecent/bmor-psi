import Conjectures.Goldbach.AlreadRationalRadical.MeasurableCells
import Conjectures.Goldbach.AlreadRationalRadical.TensorProducts
import Conjectures.Goldbach.AlreadRationalRadical.ChartPolynomialIdeals

/-! 研究张量幂和坐标推送对数值的影响，并联系加权积分与张量的对数表示。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M65247 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.Flat
open RMA
variable {L:Type*} [CRL L] {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} {Φ:Flat L ν}
  {f g h:Ω → ℝ} {x y z:L2F L} {A B:Set Ω} {S T:L}
/-- 以积分表示半径平方 -/
theorem powEqRk (hx:Φ.Rep f x):radius x^2 = ∫ ω, f ω^2 ∂ν := by
  rw [← matEqPow, Φ.lowE hx hx]
  simp only [sq]
/-- 以积分表示距离平方 -/
theorem distEqSm (hx:Φ.Rep f x) (hy:Φ.Rep g y):dist x y^2 = ∫ ω, (f ω-g ω)^2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃:Integrable (fun ω => 2*(f ω*g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄:Integrable (fun ω => f ω^2+g ω^2) ν := i₁.add i₂
  rw [intIoi, powEqRk hx, powEqRk hy, Φ.lowE hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring
/-- 化简得x=y -/
theorem isomorphicA (hx:Φ.Rep f x) (hy:Φ.Rep f y):x = y := by
  simpa using distEqSm hx hy
/-- 构造Φ.Rep所需见证 -/
theorem aevalIff (Φ:Flat L ν):Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx
/-- 改写得ν.real univ=totalRank L -/
theorem realEqRank (Φ:Flat L ν):ν.real univ = totalRank L := by
  rw [← rankuniv 0, Φ.law Φ.aevalIff, map_measureReal_apply measurable_const .univ, preimage_univ]
/-- 把val化为ν.real -/
theorem polyLePos (hx:Φ.Rep f x) (a:ℝ):val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← rankstep, Φ.law hx, map_measureReal_apply (Φ.measGt hx) measurableSet_Ici]
/-- 由law推得intEqSup -/
theorem intEqSup (hx:Φ.Rep f x) {F:ℝ → ℝ} (hF:Measurable F): ∫ t, F t ∂x.rankMes = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measGt hx).aemeasurable hF.aestronglyMeasurable]
/-- 证明F (f ω)可积 -/
theorem intgIff (hx:Φ.Rep f x) {F:ℝ → ℝ} (hF:Measurable F) :
    Integrable F x.rankMes ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.measGt hx).aemeasurable]
  rfl
/-- 要求sr10含measGt及rep -/
structure sr10 (Φ:Flat L ν) (A:Set Ω) (S:L):Prop where
  measGt:MeasurableSet A
  rep:Φ.Rep (A.indicator 1) (ofLatEl S)
/-- 将cPair展开为积分 -/
theorem sr10.lowE (hS:Φ.sr10 A S) (hx:Φ.Rep f x):cPair (ofLatEl S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.lowE hS.rep hx, ← integral_indicator hS.measGt]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]
/-- 推出val (S⊓T)=ν.real (A ∩ B) -/
theorem sr10.real6 (hS:Φ.sr10 A S) (hT:Φ.sr10 B T):val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← mat29, hS.lowE hT.rep, integral_indicator_one hT.measGt, measureReal_restrict_apply hT.measGt, inter_comm]
/-- 化简得val S=ν.real A -/
theorem sr10.evalEqC (hS:Φ.sr10 A S):val S = ν.real A := by simpa using hS.real6 hS
/-- 改写得S≤T -/
theorem sr10.mono (hS:Φ.sr10 A S) (hT:Φ.sr10 B T) (h:A ⊆ B):S ≤ T :=
  inf_eq_left.1 (RLat.aEqB3 inf_le_left (by rw [hS.real6 hT, inter_eq_left.2 h, hS.evalEqC]))
variable [IsFiniteMeasure ν]
/-- 逐点得∃S,Φ.sr10 A S -/
theorem exMvPS (Φ:Flat L ν) (hA:MeasurableSet A): ∃ S, Φ.sr10 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1:ℝ )).indicator hA.nullMeasurableSet)
  refine ⟨x.step 1, hA, ?_⟩
  have one: ∀ {a:ℝ}, 0 < a → a ≤ 1 → A.indicator (1:Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω:ω ∈ A <;> simp [hω, h₀, h₁]
  have range: ∀ ω, A.indicator (1:Ω → ℝ) ω ∈ Icc (0:ℝ) 1 := fun ω => by by_cases hω:ω ∈ A <;> simp [hω]
  convert hx
  apply APF.L2F.ext
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [stepEqTop _ h₀, eq_comm]
    refine CRL.aEqTop ?_
    rw [polyLePos hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.realEqRank]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [stepEqS _ h₀ h₁]
    exact RLat.aEqB3 (x.anti h₁) (by rw [polyLePos hx, polyLePos hx, one h₀ h₁, one one_pos le_rfl])
  · rw [stepEqBot3 _ h₁, eq_comm]
    refine CRL.aEqBot ?_
    rw [polyLePos hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]
/-- 改写得Φ.sr10 (A ∩ B) (S⊓T) -/
theorem sr10.degLeN (hS:Φ.sr10 A S) (hT:Φ.sr10 B T):Φ.sr10 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.exMvPS (hS.measGt.inter hT.measGt)
  rwa [← RLat.aEqB3 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.real6 hT, hU.evalEqC])]
/-- 改写得Φ.sr10 (A ∪ B) (S⊔T) -/
theorem sr10.smEqTop (hS:Φ.sr10 A S) (hT:Φ.sr10 B T):Φ.sr10 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.exMvPS (hS.measGt.union hT.measGt)
  have cNePow := RLat.val_sup_add_val_inf S T
  rw [hS.real6 hT, hS.evalEqC, hT.evalEqC, ← measureReal_union_add_inter hT.measGt, ← hU.evalEqC] at cNePow
  rwa [RLat.aEqB3 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]
/-- 构造Φ.sr10所需见证 -/
theorem srIci (hx:Φ.Rep f x) (a:ℝ):Φ.sr10 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.exMvPS (Φ.measGt hx measurableSet_Ici)
  have int:Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁:Integrable (fun p:ℝ × ℝ => max (p.2-a) 0) (rankMeas (ofLatEl S) x) :=
    ((intgGtMes2 _ _).sub (integrable_const a)).pos_part
  have i₂:Integrable (fun p:ℝ × ℝ => a*p.1) (rankMeas (ofLatEl S) x) := (integrableGt_2 _ _).const_mul a
  have i₃:Integrable (fun p:ℝ × ℝ => p.1*p.2-a*p.1) (rankMeas (ofLatEl S) x) :=
    (intgGtMes4 _ _).sub i₂
  have e₁: ∫ p, max (p.2-a) 0 ∂rankMeas (ofLatEl S) x = ∫ ω in f ⁻¹' Ici a, (f ω-a) ∂ν := by
    rw [← integral_map (f := fun t => max (t-a) 0) measurable_snd.aemeasurable (by fun_prop), mapsndMes,
      intEqSup hx (by fun_prop), ← integral_indicator hS.measGt]
    congr 1
    ext ω
    by_cases hω:a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂: ∫ p, (p.1*p.2-a*p.1) ∂rankMeas (ofLatEl S) x = ∫ ω in f ⁻¹' Ici a, (f ω-a) ∂ν := by
    rw [integral_sub (intgGtMes4 _ _) i₂, integral_const_mul, ← L2F.lowE, ← mes7, matIdEq,
      hS.lowE hx, hS.evalEqC, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range: ∀ᵐ p ∂rankMeas (ofLatEl S) x, p.1 ∈ Icc (0:ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [mapMes, Φ.law hS.rep]
    refine (ae_map_iff (Φ.measGt hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω:ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le:(fun p:ℝ × ℝ => p.1*p.2-a*p.1) ≤ᵐ[rankMeas (ofLatEl S) x] fun p => max (p.2-a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2-a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2-a) 0)]
  have sub:Ici (1:ℝ) ×ˢ (univ:Set ℝ) ≤ᵐ[rankMeas (ofLatEl S) x] Ici (1:ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one:p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2-a) 0])⟩
  have below:S ≤ x.step a := inf_eq_left.1 (RLat.aEqB3 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, jointIci, mesEqStep2, stepEqS2] at this))
  rwa [← RLat.aEqB3 below (by rw [polyLePos hx, hS.evalEqC])]
/-- 按定义，把rankMeas化为映射 -/
theorem distEqPow6 (hx:Φ.Rep f x) (hy:Φ.Rep g y):rankMeas x y = ν.map fun ω => (f ω, g ω) :=
  mesE _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.measGt hx).prodMk (Φ.measGt hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (srIci hx a).real6 (srIci hy b)]
    rfl
/-- 线性组合证积分为零 -/
theorem intgEqZero (hx:Φ.Rep f x) (hy:Φ.Rep g y) (hz:Φ.Rep h z)
    (inf: ∀ a b, 0 ≤ cPair (ofLatEl (y.step a ⊓ z.step b)) x) (sup: ∀ a b, 0 ≤ cPair (ofLatEl (y.step a ⊔ z.step b)) x)
    (hy0: ∀ a, cPair (ofLatEl (y.step a)) x = 0) (hz0Aux: ∀ b, cPair (ofLatEl (z.step b)) x = 0) {F:ℝ × ℝ → ℝ}
    (hF:Measurable F) (isIntIff:Integrable (fun ω => f ω*F (g ω, h ω)) ν): ∫ ω, f ω*F (g ω, h ω) ∂ν = 0 := by
  have int:Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine intEqZero2 (Φ.measGt hx) int ((Φ.measGt hy).prodMk (Φ.measGt hz)) (fun a b => ?_) hF isIntIff
  have mulBd := srIci hy a
  have constantCoeffEqAdd := srIci hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := hz0Aux b
  rw [(mulBd.degLeN constantCoeffEqAdd).lowE hx] at h₁
  rw [(mulBd.smEqTop constantCoeffEqAdd).lowE hx] at h₂
  rw [mulBd.lowE hx] at h₃
  rw [constantCoeffEqAdd.lowE hx] at h₄
  have cNePow := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) constantCoeffEqAdd.measGt
  have := congrArg (fun m => ∫ ω, f ω ∂m) cNePow
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith
/-- 将univIci x y a展开为积分 -/
theorem univEqIci (hx:Φ.Rep f x) (hy:Φ.Rep g y) (a:ℝ):univIci x y a = ∫ ω in g ⁻¹' Ici a, f ω^2 ∂ν := by
  rw [univIci, distEqPow6 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.measGt hx).prodMk (Φ.measGt hy)).aemeasurable]
  simp [mk_preimage_prod]
/-- 将univIci化为积 -/
theorem univIciE (hx:Φ.Rep f x) (hy:Φ.Rep g y) (c:ℝ≥0) (a:ℝ):univIci (c • x) y a = c^2*univIci x y a := by
  simp only [univEqIci (Φ.smul c hx) hy, univEqIci hx hy, mul_pow, integral_const_mul]
/-- 环化简，将univIci化为和 -/
theorem indicator4 (hx:Φ.Rep f x) (hy:Φ.Rep g y) (hz:Φ.Rep h z) (a:ℝ)
    (h0: ∫ ω in h ⁻¹' Ici a, f ω*g ω ∂ν = 0):univIci (APF.RMA.box x y) z a = univIci x z a+univIci y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃:Integrable (fun ω => 2*(f ω*g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄:IntegrableOn (fun ω => f ω^2+g ω^2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e: ∀ ω, (f ω+g ω)^2 = f ω^2+g ω^2+2*(f ω*g ω) := fun ω => by ring
  simp only [univEqIci (Φ.add hx hy) hz, univEqIci hx hz, univEqIci hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]
/-- 用dist x y控制两项之差 -/
theorem univDist (hx:Φ.Rep f x) (hy:Φ.Rep g y) (hz:Φ.Rep h z) (a:ℝ) :
    |√(univIci x z a) - √(univIci y z a)| ≤ dist x y := by
  have hA:MeasurableSet (h ⁻¹' Ici a) := Φ.measGt hz measurableSet_Ici
  have cut: ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(univIci x z a) = radius u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.measGt hx).indicator hA) ((Φ.memLp hx).indicator hA.nullMeasurableSet)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (valNN u), powEqRk hu, univEqIci hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, euA⟩ := cut hx
  obtain ⟨v, hvAux, ev⟩ := cut hy
  rw [euA, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [distEqSm hu hvAux, distEqSm hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω:ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _
/-- 把积分化为积 -/
theorem int5 (hx:Φ.Rep f x) (hy:Φ.Rep g y) {c:ℝ} (hc: ∀ a, univIci x y a = val (y.step a)*c)
    {F:ℝ → ℝ} (hF:Measurable F) (i₁:Integrable (fun ω => f ω^2*F (g ω)) ν)
    (i₂:Integrable (fun ω => F (g ω)) ν): ∫ ω, f ω^2*F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := intEqZero2 (f := fun ω => f ω^2-c) (G := fun ω => (g ω, g ω))
    (((Φ.measGt hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.measGt hy).prodMk (Φ.measGt hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← univEqIci hx hy, hc, setIntegral_const,
      polyLePos hy, smul_eq_mul, sub_self]
end APF.L2F.Flat
end
end

/- P.M61686 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
namespace Flat
variable {L:Type*} [CRL L] {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} {Φ:Flat L ν}
  {f g:Ω → ℝ} {x y z:L2F L} {A B:Set Ω} {S T:L}
/-- 由单调性证双向比较得S=T -/
theorem sr10.isomorphicA (hS:Φ.sr10 A S) (hT:Φ.sr10 A T):S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)
/-- 点与超平面中有Φ.sr10 B S -/
theorem sr10.congr (hS:Φ.sr10 A S) (h:A = B):Φ.sr10 B S := h ▸ hS
/-- 化简得IsOpp x y -/
theorem topA (hx:Φ.Rep f x) (hy:Φ.Rep (fun ω => -f ω) y):IsOpp x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact isomorphicA this Φ.aevalIff
/-- 化简得stepCan x y z -/
theorem comapBdL (hx:Φ.Rep f x) (hy:Φ.Rep (fun ω => -f ω) y) (hz:Φ.Rep g z):stepCan x y z := by
  rw [(topA hx hy).sEqStep, Φ.lowE hz hx, Φ.lowE hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]
/-- 改写传递Φ.Rep条件 -/
theorem repGt (hx:Φ.Rep f x) (hy:Φ.Rep g y) (h:IsOpp x y):Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measGt hx).neg (Φ.memLp hx).neg
  rwa [(topA hx hu).yE14 h (comapBdL hx hu hy)]
variable [IsFiniteMeasure ν]
/-- 改写得Φ.sr10 ∅⊥ -/
theorem sr166 (Φ:Flat L ν):Φ.sr10 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.exMvPS .empty
  rwa [← CRL.aEqBot (a := S) (by rw [hS.evalEqC, measureReal_empty])]
/-- 改写得Φ.sr10 univ⊤ -/
theorem srUniv (Φ:Flat L ν):Φ.sr10 univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.exMvPS .univ
  rwa [← CRL.aEqTop (a := S) (by rw [hS.evalEqC, Φ.realEqRank])]
/-- 取上确界保持Φ.sr10 -/
theorem sr10.srSup {J:Type*} (s:Finset J) {E:J → Set Ω} {U:J → L} (h: ∀ j ∈ s, Φ.sr10 (E j) (U j)) :
    Φ.sr10 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.sr166
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).smEqTop (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 由同余性得IsCompl S T -/
theorem sr10.isComplMap (hS:Φ.sr10 A S) (hT:Φ.sr10 Aᶜ T):IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.degLeN hT).congr (inter_compl_self A)).isomorphicA Φ.sr166),
    codisjoint_iff.2 (((hS.smEqTop hT).congr (union_compl_self A)).isomorphicA Φ.srUniv)⟩
/-- 由同余性得U=(U⊓S)⊔(U⊓T) -/
theorem sr10.split {U:L} (hS:Φ.sr10 A S) (hT:Φ.sr10 Aᶜ T) (hU:Φ.sr10 B U):U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.isomorphicA (((hU.degLeN hS).smEqTop (hU.degLeN hT)).congr (inter_union_compl B A))
/-- 逐点得Φ.Rep f x -/
theorem repA2 (hf:Measurable f) (h2:MemLp f 2 ν) (h: ∀ a, Φ.sr10 (f ⁻¹' Ici a) (x.step a)):Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from L2F.ext (funext fun a => (h a).isomorphicA (srIci hu a))]
/-- 用外延性传递Φ.Rep条件 -/
theorem natAbsA (hx:Φ.Rep f x) (c:ℝ):Φ.Rep (fun ω => f ω+c) (x.shift c) :=
  repA2 ((Φ.measGt hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (srIci hx (a-c)).congr (by ext ω; simp)
end Flat
/-- 选取Ω满足Φ.Rep -/
theorem TopConst.repGt2 {L:Type*} [CRL L] {J:Type} [Fintype J] {x x':J → L2F L} (h:TopConst x x') :
    ∃ (Ω:Type) (_:MeasurableSpace Ω) (ν:Measure Ω) (_:IsFiniteMeasure ν) (Φ:Flat L ν) (f:J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H:TopConst (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.topA j
      | inr j => exact (h.topA j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.comapBdL i j, (h.comapBdL i j).symm, (h.comapBdL i j).imp stepCan.symm stepCan.symm,
        (h.comapBdL i j).symm.imp stepCan.symm stepCan.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.isFinGtIndicator
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.repGt (rep (.inl j)) (rep (.inr j)) (h.topA j)⟩⟩
end APF.L2F
end
end

/- P.M64093 -/
section
open Finset
namespace APF.PtA
variable {P V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ:MulSec.TensObj ℚ P → ℝ}
/-- 通过φ构造matPush -/
def matPush (φ:MulSec.TensObj ℚ P → ℝ) (y:V → P) (T:(∀ v, X v) → ℚ):ℝ := φ (MulSec.mat26 (push y T))
variable (h:MulSec.smSMon φ) (y:V → P)
include h
/-- 推出0≤matPush φ y T -/
theorem matPushNonneg (T:(∀ v, X v) → ℚ):0 ≤ matPush φ y T := h.valNonneg3 _
omit [Inhabited P] in
/-- 张量赋值中matPush为零 -/
theorem valEqZero567:matPush φ y (0:(∀ v, X v) → ℚ) = 0 := h.zero _
/-- 推出1≤matPush φ y T -/
theorem oneLePush {T:(∀ v, X v) → ℚ} (hT:T ≠ 0):1 ≤ matPush φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.logBd2 _ (fun _ => t) ht
omit [Inhabited P] in
/-- 比较matPush在S和T处 -/
theorem matPushBd {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (H:RatTens S T):matPush φ y S ≤ matPush φ y T :=
  h.rkBd (H.push y)
omit [Inhabited P] in
/-- 双向比较，将matPush化为积 -/
theorem matPush2 (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) :
    matPush φ y (tensKron S T) = matPush φ y S*matPush φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.midFldGt (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.midFldGt (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl
/-- 双向比较，将matPush化为幂 -/
theorem matPushE (T:(∀ v, X v) → ℚ) (n:ℕ):matPush φ y (tensPow n T) = matPush φ y T^n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.midFldGt (fun _ x i v => x v i) fun _ => rfl
  · exact h.midFldGt (fun _ x v i => x i v) fun _ => rfl
omit [Inhabited P] in
/-- 用有限和控制matPush -/
theorem matPushBd2 {ι:Type} (s:Finset ι) (W:ι → (∀ v, X v) → ℚ) :
    matPush φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, matPush φ y (W i) := by
  have:push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [matPush, this]
  exact h.mprA s _
omit y in
omit [Inhabited P] in
/-- 双向比较核对matPush的等式 -/
theorem matPush3 {V':Type} [Fintype V'] [DecidableEq V'] (f:V → V') (T:(∀ v, X v) → ℚ) (y:V' → P) :
    matPush φ y (push f T) = matPush φ (y ∘ f) T :=
  le_antisymm (h.midFldGt (fun _ x v => x (f v) v) fun _ => rfl) (h.midFldGt (fun _ x _ => x) fun _ => rfl)
/-- 逐点得matPush φ y T≤1 -/
theorem matPushLeOne (T:(∀ v, X v) → ℚ) (hy: ∀ u v, y u = y v):matPush φ y T ≤ 1 := by
  obtain ⟨p, hp⟩: ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have:push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [matPush, this]
  exact h.logLeRk4 p T
/-- 用积控制matPush -/
theorem matLeMax [Nonempty V] {S T:(∀ v, X v) → ℚ} (hS:S ≠ 0) :
    matPush φ y (S+T) ≤
      max (matPush φ y S) (matPush φ y T)*matPush φ y (eqTens (A := Bool) (univ:Finset V)) := by
  set u := matPush φ y (eqTens (A := Bool) (univ:Finset V)) with hu
  set m := max (matPush φ y S) (matPush φ y T) with hm
  have hu1:1 ≤ u := oneLePush h y (neIffArbitrary _)
  have hm1:1 ≤ m := (oneLePush h y hS).trans (le_max_left ..)
  refine MulSec.aNonpos (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := addEqRange3 S T n
  rw [← matPushE h, hW]
  refine (matPushBd2 h y _ _).trans ((sum_le_card_nsmul _ _ ((m*u)^n) fun k hk => ?_).trans (by simp))
  have hk':k+(n-k) = n := by have := mem_range.1 hk; omega
  have hunit:matPush φ y (eqTens (A := powersetCard k (univ:Finset (Fin n))) univ) ≤ u^n := by
    rw [hu, ← matPushE h]
    refine matPushBd h y ((embCardLe (B := Fin n → Bool) _ ?_).trans (ofIsomorphicEquiv3 _ n).2).rkBd
    simpa using Nat.choose_le_two_pow n k
  refine (matPushBd h y (hres k)).trans ?_
  rw [matPush2 h, matPush2 h, matPushE h, matPushE h, mul_pow, mul_comm (m^n)]
  have hS0 := matPushNonneg h y S
  have hT0Aux := matPushNonneg h y T
  calc _ ≤ u^n*(m^k*m^(n-k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u^n*m^n := by rw [← pow_add, hk']
/-- 分类得Real.log (matPush φ y T)=0 -/
theorem logEqZero9 (T:(∀ v, X v) → ℚ) (hy: ∀ u v, y u = y v):Real.log (matPush φ y T) = 0 := by
  by_cases hT:T = 0
  · rw [hT, valEqZero567 h, Real.log_zero]
  · rw [le_antisymm (matPushLeOne h y T hy) (oneLePush h y hT), Real.log_one]
omit y in
/-- 由x和y构造logPush -/
noncomputable def logPush:TensVal P where
  val x := Real.log (matPush φ x.y x.T)
  zero y := by rw [valEqZero567 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (oneLePush h y hS)) (matPushBd h y H)
  mul S T y hS hT := by
    rw [matPush2 h, Real.log_mul (one_pos.trans_le (oneLePush h y hS)).ne'
      (one_pos.trans_le (oneLePush h y hT)).ne']
  push f T y _ := by rw [matPush3 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [logEqZero9 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (oneLePush h y hS)
    have h2 := one_pos.trans_le (oneLePush h y hT)
    have h3 := one_pos.trans_le (oneLePush h y (neIffArbitrary (A := Bool) (univ:Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (oneLePush h y hST)) (matLeMax h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (matPush φ y S) (matPush φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  const T y hy := logEqZero9 h y T hy
end APF.PtA
end

/- P.M36926 -/
section
open Finset Polynomial
namespace APF.ProdEqProdLe
/-- 求和构造截断多项式 -/
noncomputable def evalE3 (D:ℕ) (a:ℚ):ℚ[X] := ∑ i ∈ range (D+1), C (a^i)*X^(D-i)
/-- 推出(evalE3 D a).natDegree≤D -/
theorem evalLe (D:ℕ) (a:ℚ):(evalE3 D a).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
/-- 推出(R*evalE3 D a).coeff D=R.eval a -/
theorem evalIdEqEval2 {D:ℕ} (a:ℚ) {R:ℚ[X]} (hR:R.natDegree ≤ D):(R*evalE3 D a).coeff D = R.eval a := by
  rw [evalE3, mul_sum, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  have hi':i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), coeff_mul_C, Nat.sub_sub_self hi']
variable {V:Type} [DecidableEq V] {M:ℕ}
/-- 按条件分段定义ncardCard -/
noncomputable def ncardCard (D:ℕ) (s₀ s:V) (j:Fin M):ℚ[X] := if s = s₀ then evalE3 D (exMvIdeal j) else zeroNeEval j
/-- 逐项，把连乘化为积 -/
theorem ncardEqErase {S:Finset V} {s₀:V} (h:s₀ ∈ S) (D:ℕ) (j:V → Fin M) :
    ∏ s ∈ S, ncardCard D s₀ s (j s) = (∏ s ∈ S.erase s₀, zeroNeEval (j s))*evalE3 D (exMvIdeal (j s₀)) := by
  rw [← prod_erase_mul _ _ h, ncardCard, ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun s hs => ite_eq_right (ne_of_mem_erase hs)
omit [DecidableEq V] in
/-- 用S.card*M控制连乘 -/
theorem natLeCard4 (S:Finset V) (j:V → Fin M):(∏ s ∈ S, zeroNeEval (j s)).natDegree ≤ S.card*M :=
  (natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => univLeCard4 _).trans (by simp))
/-- 以乘2的积约束连乘 -/
theorem ncardLeErase {S:Finset V} {s₀:V} (h:s₀ ∈ S) (j:V → Fin M) :
    (∏ s ∈ S, ncardCard ((S.erase s₀).card*M) s₀ s (j s)).natDegree ≤ 2*((S.erase s₀).card*M) := by
  rw [ncardEqErase h, two_mul]
  exact natDegree_mul_le.trans (add_le_add (natLeCard4 _ _) (evalLe _ _))
/-- 核对系数与分段式相等 -/
theorem ncardCardE {S:Finset V} {s₀:V} (h:s₀ ∈ S) (j:V → Fin M) :
    (∏ s ∈ S, ncardCard ((S.erase s₀).card*M) s₀ s (j s)).coeff ((S.erase s₀).card*M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [ncardEqErase h, evalIdEqEval2 _ (natLeCard4 _ _), eval_prod]
  simp only [eval121, prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have H': ∀ s ∈ S, j s = j s₀ := fun s hs => by
    by_cases e:s = s₀
    · rw [e]
    · exact H s (mem_erase.2 ⟨e, hs⟩)
  exact fun u hu v hvAux => (H' u hu).trans (H' v hvAux).symm
/-- 由hw'推得szpiroEqRoot -/
theorem szpiroEqRoot {M D τ h w:ℕ} (hτ:τ ≤ M) (hh:h ≤ M) (hw:h+D = τ+w) :
    (((M-h)^2+τ*(M+2*D+(M-τ))+2*(M-τ)*w:ℕ):ℤ) =
      (2*M*D+M^2:ℕ)+((h:ℤ)-τ)^2 := by
  have hw':(w:ℤ) = h+D-τ := by omega
  push_cast [Nat.cast_sub hτ, Nat.cast_sub hh]
  rw [hw']
  ring
/-- 逐项证交换两重求和次序 -/
theorem coeffEqRange {N τ:ℕ} (k a b m:ℕ) (Q:ℚ[X]) (hQ:τ+Q.natDegree < N) :
    ∑ ρ:Fin N, C ((zeroNeEval ρ).coeff k)*X^a*(C (exMvIdeal ρ^τ)*X^b*Q.comp (C (exMvIdeal ρ)*X^m)) =
      ∑ w ∈ range (Q.natDegree+1), if k = τ+w then C (Q.coeff w)*X^(a+b+m*w) else 0 := by
  simp only [comp_eq_sum_left, sum_over_range Q (f := fun e a => C a*_^e) (by simp), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw':τ+w < N := by have := mem_range.1 hw; omega
  have key := congrArg (fun r:ℚ => C r*(C (Q.coeff w)*X^(a+b+m*w))) (coeff64 hw' k)
  simp only [map_sum, sum_mul, apply_ite C, ite_mul, map_one, map_zero, one_mul, zero_mul] at key
  rw [← key]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [map_mul, map_pow, mul_pow, pow_add, ← pow_mul]
  ring
/-- 核对系数与分段式相等 -/
theorem coeff76 {N M D τ h:ℕ} (hτ:τ ≤ M) (hh:h ≤ M) (Q:ℚ[X]) (hQ:τ+Q.natDegree < N) {i:ℕ}
    (hi:i ≤ 2*M*D+M^2) :
    (∑ ρ:Fin N, C ((zeroNeEval ρ).coeff (h+D))*X^(M-h)^2 *
        (C (exMvIdeal ρ^τ)*X^(τ*(M+2*D+(M-τ)))*Q.comp (C (exMvIdeal ρ)*X^(2*(M-τ))))).coeff i =
      if i = 2*M*D+M^2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [coeffEqRange _ _ _ _ Q hQ, finsetSum_coeff]
  by_cases e:τ = h
  · subst e
    have hE := szpiroEqRoot hτ hτ (rfl:τ+D = τ+D)
    rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
    rw [sum_eq_single D, ite_eq_left rfl, ite_eq_left rfl, hE, coeff_C_mul_X_pow]
    · intro w _ hw
      rw [ite_eq_right (by omega), coeff_zero]
    · intro hD
      rw [ite_eq_left rfl, coeff_eq_zero_of_natDegree_lt (p := Q) (by simpa using hD)]
      simp
  · rw [ite_eq_right e, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hE := szpiroEqRoot hτ hh hw
      have hpos:0 < ((h:ℤ)-τ)^2 := sq_pos_of_ne_zero (by omega)
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · exact coeff_zero _
end APF.ProdEqProdLe
end

/- P.M52881 -/
section
open Finset Polynomial
namespace APF.ProdEqProdLe
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
/-- 按条件分段定义prodMemEq -/
noncomputable def prodMemEq {M N:Type} [DecidableEq N] [Zero N] (W:Finset V) (t: ∀ v, X v × M → N → ℚ[X]) (v:V)
    (a:X v × M) (b:X v × N):ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0
/-- 反证，把求和化为积 -/
theorem sumInj {M N:Type} [Fintype N] [DecidableEq N] [Zero N] {W:Finset V} {q:V} (hq:q ∈ W)
    (t: ∀ v, X v × M → N → ℚ[X]) (T:(∀ v, X v) → ℚ) (x: ∀ v, X v × M) :
    ∑ z: ∀ v, X v × N, (∏ v, prodMemEq W t v (x v) (z v))*C (tensKron T (eqTens (A := N) W) z) =
      (∑ ρ:N, ∏ v ∈ W, t v (x v) ρ)*C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0)) (fun ρ ρ' h => ?_) _ _
    (fun z hz => ?_) fun ρ => ?_).symm
  · simpa [hq] using congrFun h q
  · by_contra h0
    have h1: ∀ v, prodMemEq W t v (x v) (z v) ≠ 0 := fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) v (mem_univ v)
    have h2: ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
      by_contra h
      simp [tensKron, eqTens, h] at h0
    refine hz ⟨(z q).2, funext fun v => ?_⟩
    have h3 := h1 v
    by_cases hvAux:v ∈ W
    · have h4:(z v).1 = (x v).1 := by
        by_contra h
        simp [prodMemEq, hvAux, h] at h3
      simp only [hvAux, ite_true]
      exact Prod.ext h4.symm (h2 q hq v hvAux)
    · have h4:z v = ((x v).1, 0) := by
        by_contra h
        simp [prodMemEq, hvAux, h] at h3
      simp only [hvAux, ite_false, h4]
  · have hu:eqTens (A := N) W (fun v => if v ∈ W then ρ else 0) = 1 :=
      ite_eq_left fun u hu v hvAux => by simp only [hu, hvAux, ite_true]
    simp only [tensKron, hu, mul_one]
    congr 1
    rw [← prod_ite_mem_eq]
    refine prod_congr rfl fun v _ => ?_
    by_cases hvAux:v ∈ W <;> simp [prodMemEq, hvAux]
/-- 按条件分段定义matEqEval -/
noncomputable def matEqEval {M:ℕ} (N D:ℕ) (q s₀:V) (c: ∀ v, X v → Fin M) (v:V) (a:X v × Fin M) (ρ:Fin N) :
    ℚ[X] :=
  if v = q then C ((zeroNeEval ρ).coeff (a.2+D))*Polynomial.X^(M-a.2)^2
  else (if v = s₀ then C (exMvIdeal ρ^(c v a.1:ℕ))*Polynomial.X^(c v a.1*(M+2*D+(M-c v a.1))) else 1) *
    (ncardCard D s₀ v a.2).comp (C (exMvIdeal ρ)*Polynomial.X^(2*(M-c v a.1)))
omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
/-- 逐项，把连乘化为积 -/
theorem insertEqCoeff {M:ℕ} (N D:ℕ) {S:Finset V} {q s₀:V} (hq:q ∉ S) (hs:s₀ ∈ S) (c: ∀ v, X v → Fin M)
    (x: ∀ v, X v × Fin M) {τ:Fin M} (hτ: ∀ s ∈ S, c s (x s).1 = τ) (ρ:Fin N) :
    ∏ v ∈ insert q S, matEqEval N D q s₀ c v (x v) ρ =
      C ((zeroNeEval ρ).coeff ((x q).2+D))*Polynomial.X^(M-(x q).2)^2 *
        (C (exMvIdeal ρ^(τ:ℕ))*Polynomial.X^(τ*(M+2*D+(M-τ))) *
          (∏ s ∈ S, ncardCard D s₀ s (x s).2).comp (C (exMvIdeal ρ)*Polynomial.X^(2*(M-τ)))) := by
  rw [prod_insert hq, matEqEval, ite_eq_left rfl, Polynomial.prod_comp]
  congr 1
  have h: ∀ s ∈ S, matEqEval N D q s₀ c s (x s) ρ =
      (if s = s₀ then C (exMvIdeal ρ^(τ:ℕ))*Polynomial.X^(τ*(M+2*D+(M-τ))) else 1) *
        (ncardCard D s₀ s (x s).2).comp (C (exMvIdeal ρ)*Polynomial.X^(2*(M-τ))) := fun s hs => by
    rw [matEqEval, ite_eq_right (ne_of_mem_of_not_mem hs hq), hτ s hs]
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite_eq', ite_eq_left hs]
omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
/-- 由insertEqCoeff推得cardEqPow3 -/
theorem cardEqPow3 {M:ℕ} {S:Finset V} {q s₀:V} (hq:q ∉ S) (hs:s₀ ∈ S) (c: ∀ v, X v → Fin M)
    (x: ∀ v, X v × Fin M) (hc: ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D:ℕ}
    (hD:D = (S.erase s₀).card*M) {i:ℕ} (hi:i ≤ 2*M*D+M^2) :
    (∑ ρ:Fin (2*S.card*M+1), ∏ v ∈ insert q S, matEqEval (2*S.card*M+1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2*M*D+M^2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  have hdegAux:(c s₀ (x s₀).1:ℕ)+(∏ s ∈ S, ncardCard D s₀ s (x s).2).natDegree < 2*S.card*M+1 := by
    have h1 := ncardLeErase hs fun s => (x s).2
    have h2 := (c s₀ (x s₀).1).2
    rw [← hD] at h1
    rw [← card_erase_add_one hs, mul_assoc, add_mul, ← hD]
    omega
  simp only [insertEqCoeff _ D hq hs c x fun s h => hc s h s₀ hs]
  rw [coeff76 (c s₀ (x s₀).1).2.le (x q).2.2.le _ hdegAux hi]
  subst hD
  have hτ:(c s₀ (x s₀).1:ℕ) = (x q).2 ↔ ∀ u ∈ S, c u (x u).1 = (x q).2 :=
    ⟨fun h u hu => (hc u hu s₀ hs).trans (Fin.ext h), fun h => congrArg Fin.val (h s₀ hs)⟩
  simp only [ncardCardE hs fun s => (x s).2, ite_and, hτ]
  split_ifs <;> rfl
end APF.ProdEqProdLe
end

/- P.M37214 -/
section
open Finset
namespace APF
namespace MemMaxMax
variable {O:MemMaxMax} {p q:ℝ → ℕ → Prop}
/-- 要求存在n₀满足有界条件 -/
def ChainValid (O:MemMaxMax) (p:ℝ → ℕ → Prop):Prop := ∃ n₀ ∈ O.mem, ∀ C:ℝ, 1 ≤ C → ∀ n:ℕ, n₀ C ≤ n → p C n
/-- 张量赋值中有O.ChainValid q -/
theorem ChainValid.mono (h:O.ChainValid p) (hpq: ∀ C, 1 ≤ C → ∀ n, p C n → q C n):O.ChainValid q :=
  let ⟨f, hf, h⟩ := h
  ⟨f, hf, fun C hC n hn => hpq C hC n (h C hC n hn)⟩
/-- 构造O.ChainValid所需见证 -/
theorem ChainValid.depGt (h:O.ChainValid p) (h':O.ChainValid q):O.ChainValid fun C n => p C n ∧ q C n := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  obtain ⟨k, hk, hfg⟩ := O.max f hf g hg
  exact ⟨k, hk, fun C hC n hn => ⟨h C hC n ((hfg C hC).1.trans hn), h' C hC n ((hfg C hC).2.trans hn)⟩⟩
/-- 用n控制O.ChainValid -/
theorem constLe (O:MemMaxMax) (n₁:ℝ):O.ChainValid fun _ n => n₁ ≤ n :=
  ⟨_, O.const n₁, fun _ _ _ hn => hn⟩
/-- 线性组合传递O.ChainValid条件 -/
theorem ChainValid.evalIff (h:O.ChainValid p) {K:ℝ} (hK:1 ≤ K) :
    O.ChainValid fun C n => K*C ≤ n ∧ ∀ l:ℕ, n ≤ K*l → p (K*C) l := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, hfg⟩ := O.max f hf _ (O.const 0)
  obtain ⟨k, hk, hgk⟩ := O.lin g hg K hK
  refine ⟨k, hk, fun C hC n hn => ?_⟩
  have hKC:1 ≤ K*C := one_le_mul_of_one_le_of_one_le hK hC
  have h1 := (hgk C hC).trans hn
  have h2:0 ≤ K*g (K*C) := mul_nonneg (zero_le_one.trans hK) (hfg _ hKC).2
  refine ⟨by linarith, fun l hl => h _ hKC l ((hfg _ hKC).1.trans ?_)⟩
  exact le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le hK)
/-- 由单调性传递O.ChainValid条件 -/
theorem ChainValid.mulGt8 (h:O.ChainValid p) {K:ℝ} (hK:1 ≤ K):O.ChainValid fun C n => K*C ≤ n ∧ p (K*C) n :=
  (h.evalIff hK).mono fun _ _ n hn => ⟨hn.1, hn.2 n (le_mul_of_one_le_left n.cast_nonneg hK)⟩
end MemMaxMax
namespace AccPow
/-- 用Real.exp (-b)控制指数 -/
theorem expBd15 {a a' b:ℝ} (h:b+1 ≤ a) (h':b+1 ≤ a') :
    Real.exp (-a)+Real.exp (-a') ≤ Real.exp (-b) := by
  have h1:Real.exp (-a) ≤ Real.exp (-(b+1)) := Real.exp_le_exp.2 (by linarith)
  have h2:Real.exp (-a') ≤ Real.exp (-(b+1)) := Real.exp_le_exp.2 (by linarith)
  have h3:Real.exp (-b) = Real.exp (-(b+1))*Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.add_one_le_exp 1
  have h5 := Real.exp_pos (-(b+1))
  nlinarith
/-- 线性组合得x≤Real.exp x -/
theorem expBd9 (x:ℝ):x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
/-- 改写得x^n≤Real.exp (x*n) -/
theorem powLeExp2 {x:ℝ} (hx:0 ≤ x) (n:ℕ):x^n ≤ Real.exp (x*n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (expBd9 x) n
/-- 改写得r*n≤Real.exp (η*n) -/
theorem mulLeExp {r η:ℝ} (hη:0 < η) {n:ℕ} (hn:2*r/η^2 ≤ n):r*n ≤ Real.exp (η*n) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := η*n) (by positivity)
  rw [div_le_iff₀ (by positivity)] at hn
  have h2 := mul_le_mul_of_nonneg_right hn n.cast_nonneg
  have h3:0 ≤ η*n := by positivity
  nlinarith
/-- 选取a控制指数 -/
theorem expBd5 {η C:ℝ} (hη:0 < η) (hC:1 ≤ C) {n:ℕ} (short3:C ≤ n) (hn:(9+4/η^2)/η ≤ n) :
    ∃ a:ℕ, (a:ℝ) ≤ Real.exp (2*(η*n)) ∧
      Real.exp (η*n)*Real.exp (Real.exp (η*n))^2/2^a ≤ Real.exp (-(C*n+1)) := by
  set E := Real.exp (η*n) with hE
  set b := 1+C*n+η*n+2*E with hb
  have isNilpotentCoeff_2:0 ≤ η*n := by positivity
  have hE1:1 ≤ E := Real.one_le_exp isNilpotentCoeff_2
  have hE2Aux:η*n ≤ E := expBd9 _
  have hb0Aux:0 ≤ 2*b := by positivity
  refine ⟨⌈2*b⌉₊, (Nat.ceil_lt_add_one hb0Aux).le.trans ?_, ?_⟩
  · have h1:C*n ≤ 2/η^2*E := by
      have := Real.quadratic_le_exp_of_nonneg isNilpotentCoeff_2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h2:C*n*η^2 ≤ n*n*η^2 := by gcongr
      nlinarith
    have h2:9+4/η^2 ≤ E := by
      rw [div_le_iff₀' hη] at hn
      exact hn.trans hE2Aux
    have h3:2*b+1 ≤ (9+4/η^2)*E := by
      have:(9+4/η^2)*E = 9*E+2*(2/η^2*E) := by ring
      linarith
    rw [two_mul (η*n), Real.exp_add]
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · have h1:Real.exp b ≤ 2 ^ ⌈2*b⌉₊ := by
      have h2:Real.exp (1/2) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        linarith [Real.log_two_gt_d9]
      calc Real.exp b ≤ Real.exp (⌈2*b⌉₊ * (1/2)) := Real.exp_le_exp.2 (by linarith [Nat.le_ceil (2*b)])
        _ ≤ 2 ^ ⌈2*b⌉₊ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [sq, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hE]
    congr 1
    ring
end AccPow
end APF
end

/- P.M41801 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
namespace AccPow
/-- 用绝对值和定义expLeY -/
noncomputable def expLeY (T:(∀ v, Y v) → ℚ):ℝ := ∑ y, |(T y:ℝ)|
/-- 张量赋值中有0≤expLeY T -/
theorem valNonneg35 (T:(∀ v, Y v) → ℚ):0 ≤ expLeY T := sum_nonneg fun _ _ => abs_nonneg _
/-- 用expLeY T控制绝对值 -/
theorem singleLeAbsNonnegLe (T:(∀ v, Y v) → ℚ) (y: ∀ v, Y v): |(T y:ℝ)| ≤ expLeY T :=
  single_le_sum (f := fun y => |(T y:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)
/-- 推出expLeY (tensPow n T)=expLeY T^n -/
theorem pow108 (n:ℕ) (T:(∀ v, Y v) → ℚ):expLeY (tensPow n T) = expLeY T^n := by
  rw [expLeY, expLeY, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [tensPow, abs_prod, Equiv.piComm]
/-- 用指数控制expLeY -/
theorem expBd37 (n:ℕ) (T:(∀ v, Y v) → ℚ):expLeY (tensPow n T) ≤ Real.exp (expLeY T*n) :=
  (pow108 n T).trans_le (powLeExp2 (valNonneg35 T) n)
/-- 将Fintype.card化为幂 -/
theorem card26 (X:V → Type) [∀ v, Fintype (X v)] (n:ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v)^n := by
  simp [Fintype.card_pi, prod_pow]
/-- 给出detGtBlocks的取值规则 -/
def detGtBlocks (l m:ℕ) (A:Type):(Fin l → Fin m → A) ≃ (Fin (l*m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (Y v)] in
/-- 换指标核对tensPow的等式 -/
theorem mul342 (l m:ℕ) (T:(∀ v, Y v) → ℚ) (z: ∀ v, Fin l → Fin m → Y v) :
    tensPow l (tensPow m T) z = tensPow (l*m) T fun v => detGtBlocks l m _ (z v) := by
  simp only [tensPow]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [detGtBlocks]
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 选取g₀实现tensPow等式 -/
theorem addEqMul11 (l m r:ℕ) (S:(∀ v, X v) → ℚ) :
    ∃ (g₀: ∀ v, (Fin (l*m+r) → X v) → Fin r → X v) (g₁: ∀ v, (Fin (l*m+r) → X v) → Fin l → Fin m → X v),
      ∀ x, tensPow (l*m+r) S x = tensPow r S (fun v => g₀ v (x v))*tensPow l (tensPow m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (detGtBlocks l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [mul342, mul_comm (tensPow r S _)]
  simp only [Equiv.apply_symm_apply, tensPow, Fin.prod_univ_add]
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] [(v : V) → Fintype (Y v)] in
/-- 化简证tensPow与tensKron换序 -/
theorem equiv10 (n:ℕ) (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) (z: ∀ v, Fin n → X v × Y v) :
    tensPow n (tensKron S T) z = tensKron (tensPow n S) (tensPow n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [tensPow, tensKron, prod_mul_distrib]
omit [DecidableEq V] in
/-- 逐点，把tensPow化为eqTens -/
theorem univUniv2 {A:Type} [DecidableEq A] (n:ℕ) :
    tensPow n (eqTens (A := A) (univ:Finset V)) = eqTens (A := Fin n → A) univ := by
  funext z
  simp only [tensPow, eqTens, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl
end AccPow
open AccPow
variable {O:MemMaxMax} [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {U:(∀ v, Z v) → ℚ}
omit [(v : V) → Fintype (X v)] [Nonempty V] in
/-- 推出SignCard θ acc' J S T -/
theorem SignCard.mono {θ acc acc':ℝ} {J:ℕ} (h:SignCard θ acc J S T) (ha:acc ≤ acc') :
    SignCard θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩
omit [(v : V) → Fintype (X v)] in
/-- 清分母得MemExp O S T -/
theorem MemExp.algMap20 (hT:Integral T)
    (h: ∀ η:ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C:ℝ, 1 ≤ C → ∀ n:ℕ, n₀ C ≤ n → ∀ θ:ℝ,
      CardAcc θ (Real.exp (-C*n)) (Real.exp (η*n)) (Real.exp (Real.exp (η*n))) (tensPow n S) (tensPow n T)) :
    MemExp O S T := by
  intro η hη
  set η' := η/(2*Fintype.card V+3) with existsCongr
  have hLtMin2:0 < η' := by positivity
  refine ((MemMaxMax.ChainValid.mulGt8 (h η' hLtMin2) one_le_two).depGt (O.constLe ((9+4/η'^2)/η'))).mono ?_
  rintro C hC n ⟨⟨short3, h⟩, hn⟩ θ
  obtain ⟨a, ha, hErrBd⟩ := expBd5 hLtMin2 hC (by linarith) hn
  obtain ⟨J, hJA, hA⟩ := (h θ).cardBd74 (hT.rkEqSm n) a
  refine ⟨J, hJA.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η'*n)*Real.exp (2*(η'*n))^(Fintype.card V+1) := by gcongr
      _ = Real.exp (η*n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, existsCongr]
        congr 1
        push_cast
        field_simp
        ring
  · have h1:1 ≤ C*n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl hErrBd).trans (expBd15 (by linarith) le_rfl)
omit [(v : V) → Fintype (X v)] in
/-- 由单调性得MemExp O S T -/
theorem MemExp.depGtConstLe (hT:Integral T) (r:ℝ)
    (h: ∀ η:ℝ, 0 < η → O.ChainValid fun C n => ∀ θ:ℝ,
      CardAcc θ (Real.exp (-C*n)) (Real.exp (η*n)) (Real.exp (r*n)) (tensPow n S) (tensPow n T)):MemExp O S T :=
  MemExp.algMap20 hT fun η hη => ((h η hη).depGt (O.constLe (2*r/η^2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (mulLeExp hη hn.2))
omit [(v : V) → Fintype (X v)] [Nonempty V] in
/-- 选取r控制0 -/
theorem MemExp.approx (h:MemExp O S T): ∃ r:ℝ, 0 ≤ r ∧ ∀ η:ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C:ℝ, 1 ≤ C → ∀ n:ℕ,
    n₀ C ≤ n → ∀ θ:ℝ,
      CardAcc θ (Real.exp (-C*n)) (Real.exp (η*n)) (Real.exp (r*n)) (tensPow n S) (tensPow n T) := by
  refine ⟨expLeY T, valNonneg35 T, fun η hη => MemMaxMax.ChainValid.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, hJA, hA⟩ := hn θ
  exact (hA.acc2 (Real.one_le_exp (mul_nonneg (valNonneg35 T) n.cast_nonneg)) (expBd37 n T)).mono le_rfl hJA le_rfl
end APF
end

/- P.M16271 -/
section
open Finset
namespace APF.ProjVarsCond2
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
/-- 构造MaxH所需见证 -/
theorem intAux11 {κ:Type} [Fintype κ] [DecidableEq κ] {T:(∀ v, X v) → ℚ} (y₀: ∀ v, X v) (h₀:T y₀ = 1)
    {m:ℕ} (hm:Fintype.card κ ≤ m):MaxH (intA (X := fun _:κ => X) fun _ => T) (tensPow m T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simpa using hm)
  refine MaxH.sub' (fun v x => Function.extend e x fun _ => y₀ v) fun x => ?_
  refine Fintype.prod_of_injective e e.injective _ _ (fun i hi => ?_) fun k => ?_
  · simp only [Function.extend_apply' _ _ _ hi, h₀]
  · simp only [e.injective.extend_apply]
variable {W:Type} [Fintype W] [DecidableEq W] (A:W → Type) [∀ w, Fintype (A w)]
omit [Fintype W] in
/-- 选取c使x=c -/
theorem encE (s:Finset W) {B:Type} [Fintype B] (h: ∏ w ∈ s, Fintype.card (A w) ≤ Fintype.card B) :
    ∃ c:(∀ w, A w) → B, ∀ x y, c x = c y ↔ ∀ w ∈ s, x w = y w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ∀ w:s, A w) (β := B)
    (by rwa [Fintype.card_pi, prod_coe_sort s fun w => Fintype.card (A w)])
  refine ⟨fun x => e fun w => x w, fun x y => ?_⟩
  simp [funext_iff]
/-- 用条件集定义sub124 -/
def sub124 (en:W → Bool → V) (e:V × V):Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}
omit [Fintype V] in
/-- 分类求eqTens的值 -/
private theorem logCard4 {B:Type} [DecidableEq B] (u v:V) (y:V → B) :
    eqTens {u, v} y = if y u = y v then 1 else 0 := by
  by_cases h:y u = y v <;> simp [eqTens, h]
/-- 用H推出MaxH -/
theorem logIdInt [∀ w, DecidableEq (A w)] (en:W → Bool → V) (E:Finset (V × V)) (m N:E → ℕ)
    (hE: ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h: ∀ e:E, ∏ w ∈ sub124 en e, Fintype.card (A w) ≤ N e^m e) :
    MaxH (logE en A) (intA (ι := Σ e:E, Fin (m e)) (X := fun k _ => Fin (N k.1))
      fun k => eqTens {k.1.1.1, k.1.1.2}) := by
  choose c hc using fun e:E => encE A (sub124 en e) (B := Fin (m e) → Fin (N e)) (by simpa using h e)
  refine MaxH.sub' (fun _ x k => c k.1 x k.2) fun z => ?_
  have key:(∀ w, z (en w false) w = z (en w true) w) ↔ ∀ e:E, c e (z e.1.1) = c e (z e.1.2) := by
    simp only [hc, sub124, mem_filter, mem_univ, true_and]
    refine ⟨fun H e w hw => ?_, fun H w => ?_⟩
    · rw [← hw.2]
      exact H w
    · by_cases hw:en w false = en w true
      · rw [hw]
      · exact H ⟨_, (hE w).resolve_left hw⟩ w ⟨hw, rfl⟩
  by_cases hz: ∀ e:E, c e (z e.1.1) = c e (z e.1.2)
  · rw [logE, ite_eq_left (key.2 hz)]
    exact (prod_eq_one fun k _ => (logCard4 _ _ _).trans (ite_eq_left (congrFun (hz k.1) k.2))).symm
  · rw [logE, ite_eq_right (mt key.1 hz)]
    simp only [funext_iff, not_forall] at hz
    obtain ⟨e, i, hi⟩ := hz
    exact (prod_eq_zero (mem_univ (Sigma.mk e i)) ((logCard4 _ _ _).trans (ite_eq_right hi))).symm
omit [Fintype W] [DecidableEq W] in
/-- 用指数控制基数 -/
theorem cardLeExp4 [∀ w, Nonempty (A w)] (s:Finset W) {x:ℝ} {m:ℕ}
    (h: ∑ w ∈ s, Real.log (Fintype.card (A w)) ≤ m*x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈Real.exp x⌉₊ ^ m := by
  have hpos: ∀ w ∈ s, (0:ℝ) < Fintype.card (A w) := fun w _ => Nat.cast_pos.2 Fintype.card_pos
  have h1:(∏ w ∈ s, (Fintype.card (A w):ℝ)) ≤ Real.exp x^m := by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (prod_pos hpos), Real.log_prod fun w hw => (hpos w hw).ne']
    exact h
  exact_mod_cast h1.trans (pow_le_pow_left₀ (Real.exp_pos x).le (Nat.le_ceil _) m)
omit [Fintype V] in
/-- 由sum_coe_sort推得sumBd59 -/
theorem sumBd59 (en:W → Bool → V) (E:Finset (V × V)) {f:W → ℝ} (hf: ∀ w, 0 ≤ f w) :
    ∑ e:E, ∑ w ∈ sub124 en e, f w ≤ ∑ w, f w := by
  rw [sum_coe_sort E fun e => ∑ w ∈ sub124 en e, f w, ← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hf w
  · intro e _ e' _ hNeA
    exact disjoint_left.2 fun w hw hw' => hNeA ((mem_filter.1 hw).2.2.symm.trans (mem_filter.1 hw').2.2)
end APF.ProjVarsCond2
end

/- P.M00506 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
namespace TensVal
variable {P Q:Type} (F:TensVal P)
/-- 由同余性得F=G -/
theorem ext {F G:TensVal P} (h:F.val = G.val):F = G := by
  cases F; cases G; congr
/-- 双向比较证F.val为零 -/
private theorem valEqOne (y:V → P):F.val (labT (PtA.ackMem V) y) = 0 := by
  have h0 := PtA.one_ne_zero' (V := V)
  have h1:RatTens (tensKron (PtA.ackMem V) (PtA.ackMem V)) (PtA.ackMem V) :=
    RatTens.sub' (fun _ _ => ()) fun _ => by simp [tensKron, PtA.ackMem]
  have h2:RatTens (PtA.ackMem V) (tensKron (PtA.ackMem V) (PtA.ackMem V)) :=
    RatTens.sub' (fun _ _ => ((), ())) fun _ => by simp [tensKron, PtA.ackMem]
  have := le_antisymm (F.mono _ _ y h1 (valNeZero9 h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith
/-- 推出F.val (labT T y)=0 -/
private theorem valEqZero786 [IsEmpty V] (T:(∀ v, X v) → ℚ) (y:V → P):F.val (labT T y) = 0 :=
  F.const T y fun u => isEmptyElim u
/-- 逐点得0≤F.val (labT T y) -/
private theorem valNonneg404 (T:(∀ v, X v) → ℚ) (y:V → P):0 ≤ F.val (labT T y) := by
  by_cases hT:T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.valEqZero786]
  have h:RatTens (PtA.ackMem V) T := by
    convert RatTens.prodGt7 (X := fun _:V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [PtA.ackMem]
  exact (F.valEqOne y).symm.trans_le (F.mono _ _ y h PtA.one_ne_zero')
/-- 张量赋值中有0≤F.val x -/
theorem valNonneg3 (x:LabTens P):0 ≤ F.val x := F.valNonneg404 x.T x.y
/-- 分类，比较val第1参数的影响 -/
theorem rkBd {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h:RatTens S T) (y:V → P) :
    F.val (labT S y) ≤ F.val (labT T y) := by
  by_cases hS:S = 0
  · rw [hS, F.zero]; exact F.valNonneg3 _
  · exact F.mono S T y h hS
/-- labT S y换成labT T y不改变val -/
protected theorem congr {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h:ProtectedH S T) (y:V → P) :
    F.val (labT S y) = F.val (labT T y) := le_antisymm (F.rkBd h.1.rkBd y) (F.rkBd h.2.rkBd y)
/-- 化简证核对labT对val的影响 -/
protected theorem smul {c:ℚ} (hc:c ≠ 0) (T:(∀ v, X v) → ℚ) (y:V → P) :
    F.val (labT (c • T) y) = F.val (labT T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.valEqZero786, F.valEqZero786]
  refine le_antisymm (F.rkBd (RatTens.smul c T) y) (F.rkBd ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using RatTens.smul c⁻¹ (c • T)
/-- 分类时用和控制F.val -/
theorem mulLeMax (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ) (y:V → P) :
    F.val (labT (tensKron S T) y) ≤ F.val (labT S y)+F.val (labT T y) := by
  by_cases h:tensKron S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.valNonneg3 _) (F.valNonneg3 _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [tensKron])
/-- 双向比较得F.val (labT S y)=0 -/
private theorem valEqZero796 {S:(∀ v, X v) → ℚ} (h: ∀ z, S z = 1) (y:V → P):F.val (labT S y) = 0 :=
  le_antisymm ((F.rkBd (RatTens.sub' (T := PtA.ackMem V) (fun _ _ => ()) h) y).trans (F.valEqOne y).le) (F.valNonneg3 _)
/-- 将F.val展开为有限和 -/
private theorem prodEqSum17 {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v, Fintype (X i v)]
    (T: ∀ i, (∀ v, X i v) → ℚ) (h: ∀ i, T i ≠ 0) (y:V → P) (s:Finset ι) :
    F.val (labT (fun z: ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (labT (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.valEqZero796 (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0:(fun z: ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.rkBd (RatTens.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.rkBd (RatTens.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, tensKron, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
/-- 将F.val展开为求和 -/
protected theorem intA {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v, Fintype (X i v)]
    (T: ∀ i, (∀ v, X i v) → ℚ) (h: ∀ i, T i ≠ 0) (y:V → P) :
    F.val (labT (intA T) y) = ∑ i, F.val (labT (T i) y) := F.prodEqSum17 T h y univ
/-- 逐点，将F.val化为积 -/
protected theorem pow (T:(∀ v, X v) → ℚ) (y:V → P) (n:ℕ):F.val (labT (tensPow n T) y) = n*F.val (labT T y) := by
  by_cases hT:T ≠ 0
  · rw [intId4, F.intA _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.valEqZero796 (fun _ => by simp [tensPow]) y
  · rw [show tensPow (n+1) (0:(∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [tensPow], F.zero]
/-- 分类证核对labT对val的影响 -/
theorem push' [Fintype V'] [DecidableEq V'] (h:V → V') (T:(∀ v, X v) → ℚ) (y:V' → P) :
    F.val (labT (APF.push h T) y) = F.val (labT T (y ∘ h)) := by
  by_cases hT:T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT
/-- 逐点，比较val第1参数的影响 -/
theorem valNonnegNeIffLe [Fintype V'] [DecidableEq V'] {X':V' → Type} [∀ v, Fintype (X' v)] (h:V → V')
    (S:(∀ v, X' v) → ℚ) (T:(∀ v, X v) → ℚ) (a: ∀ v', X' v' → ℚ) (r: ∀ v, X' (h v) → X v)
    (hS: ∀ z, S z = (∏ v', a v' (z v'))*T fun v => r v (z (h v))) (y:V' → P) :
    F.val (labT S y) ≤ F.val (labT T (y ∘ h)) := by
  by_cases hT:T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.valNonneg3 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.rkBd (RatTens.midFldGt a (fun v' x v => if hvAux:h v = v' then r v (hvAux ▸ x) else t v) fun z => ?_) y
  simp [hS, APF.push]
/-- 把联合val分解为两项和 -/
theorem inlE21 [Fintype V'] [DecidableEq V'] {X':V' → Type} [∀ v, Fintype (X' v)] {W:V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S:(∀ v, X v) → ℚ) (T:(∀ v, X' v) → ℚ) (hS:S ≠ 0) (hT:T ≠ 0)
    (l: ∀ v, W (.inl v) ≃ X v) (r: ∀ v, W (.inr v) ≃ X' v) (y:V ⊕ V' → P) :
    F.val (labT (fun z: ∀ v, W v => S (fun v => l v (z (.inl v)))*T fun v => r v (z (.inr v))) y) =
      F.val (labT S (y ∘ .inl))+F.val (labT T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.rkBd (T := tensKron (fun z: ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z: ∀ v, W v => T fun v => r v (z (.inr v))) (RatTens.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.mulLeMax _ _ y).trans (add_le_add
      (F.valNonnegNeIffLe Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.valNonnegNeIffLe Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (pushNeZero hS _) (pushNeZero hT _)]
    refine F.rkBd (RatTens.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [tensKron, APF.push]
/-- 将F.val化为积 -/
private theorem logCard16 {A:Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S:Finset V) (c:ℝ) (y:V → P) :
    F.val (labT (eqTens (A := A) S) y) = c*Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.valEqZero786 _ y
  · rw [Subsingleton.elim (eqTens (A := A) S) 0]; exact F.zero y
/-- 将F.val化为积 -/
private theorem univLog3 (y:V → P) :
    F.val (labT (eqTens (A := Bool) (univ:Finset V)) y) = F.g y*Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm
/-- 将F.val化为积 -/
private theorem univ5 {A:Type} [Fintype A] [DecidableEq A] (n:ℕ) (y:V → P) :
    F.val (labT (eqTens (A := Fin n → A) (univ:Finset V)) y) =
      n*F.val (labT (eqTens (A := A) (univ:Finset V)) y) := by
  rw [← F.congr (ofIsomorphicEquiv3 univ n) y, F.pow]
/-- 线性组合，将F.val化为积 -/
protected theorem mvPE {A:Type} [Fintype A] [DecidableEq A] (y:V → P) :
    F.val (labT (eqTens (A := A) (univ:Finset V)) y) = F.g y*Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.logCard16 _ _ y
  have hq:0 < Fintype.card A := Fintype.card_pos
  have hg:0 ≤ F.g y := div_nonneg (F.valNonneg3 _) (Real.log_nonneg one_le_two)
  have hb := F.univLog3 y
  have key: ∀ n:ℕ, |n*(F.val (labT (eqTens (A := A) (univ:Finset V)) y)-F.g y*Real.log (Fintype.card A))| ≤
      F.g y*Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A^n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.rkBd (embCardLe (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).rkBd y
    have primrecGtUnpair := F.rkBd (embCardLe (A := Fin n → A) (B := Fin (k+1) → Bool) univ (by simpa using h2)).rkBd y
    rw [F.univ5, F.univ5, hb] at u1 primrecGtUnpair
    have l1:k*Real.log 2 ≤ n*Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have l2A:n*Real.log (Fintype.card A) ≤ (k+1:ℕ)*Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have prodEqMul := mul_le_mul_of_nonneg_left l2A hg
    push_cast at primrecGtUnpair prodEqMul
    rw [abs_le]
    constructor <;> linarith
  have := PtA.aNonpos2 fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
/-- 双向比较，将F.val化为积 -/
theorem logCard2 {A:Type} [Fintype A] [DecidableEq A] (S:Finset V) (y:V → P) :
    F.val (labT (eqTens (A := A) S) y) = (F.g fun v:S => y v)*Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.logCard16 _ _ y
  rw [← F.mvPE]
  refine le_antisymm (F.valNonnegNeIffLe Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [eqTens]
  · refine (F.push' Subtype.val (eqTens (A := A) (univ:Finset S)) y).symm.trans_le (F.rkBd ?_ y)
    refine RatTens.sub' (fun v x => if hvAux:v ∈ S then x ⟨v, hvAux⟩ else a₀) fun z => ?_
    unfold APF.push eqTens
    congr 1
    refine propext ⟨fun H u hu v hvAux => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, hvAux] using H ⟨u, hu⟩ (mem_univ _) ⟨v, hvAux⟩ (mem_univ _)
    · simpa using H u u.2 v v.2
/-- 张量赋值中有0≤F.g y -/
theorem valNonneg17 (y:V → P):0 ≤ F.g y := div_nonneg (F.valNonneg3 _) (Real.log_nonneg one_le_two)
/-- 逐点得F.g y≤F.g y' -/
theorem isEmptyZeroDivLe [Fintype V'] [DecidableEq V'] {y:V → P} {y':V' → P} (h:Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.valEqZero786, zero_div]; exact F.valNonneg17 _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl:y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.rkBd (PtA.push7 f) y'
/-- 双向比较得F.g y=F.g y' -/
theorem leLogEq [Fintype V'] [DecidableEq V'] {y:V → P} {y':V' → P} (h:Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.isEmptyZeroDivLe h.le) (F.isEmptyZeroDivLe h.ge)
/-- 用外延性，将F.val化为积 -/
theorem logCard4 {A:Type} [Fintype A] [DecidableEq A] (u v:V) (y:V → P) :
    F.val (labT (eqTens (A := A) {u, v}) y) = F.d (y u) (y v)*Real.log (Fintype.card A) := by
  rw [F.logCard2, d, F.leLogEq (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]
/-- 逐项，将val写成对数平均值 -/
protected theorem logE {E:Type} [Fintype E] [DecidableEq E] (en:E → Bool → V) (A:E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y:V → P):F.val (labT (logE en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true))*Real.log (Fintype.card (A e)) := by
  rw [PtA.logEqInt]
  refine (F.intA _ (fun e => neIffArbitrary _) y).trans (sum_congr rfl fun e _ => F.logCard4 ..)
/-- 张量赋值中有0≤F.d p q -/
theorem valNonneg14 (p q:P):0 ≤ F.d p q := F.valNonneg17 _
/-- 分类得F.d p p=0 -/
theorem valEqZero35 (p:P):F.d p p = 0 := by
  rw [d, g, F.const _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]
/-- 用外延性证F.d的对称性 -/
theorem orCommEq (p q:P):F.d p q = F.d q p := F.leLogEq (by ext; simp [or_comm])
/-- 用对数控制F.val -/
theorem move (T:(∀ v, X v) → ℚ) (y:V → P) (v:V) (q:P) (A:Finset (X v)) (hA: ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (labT T (Function.update y v q)) ≤ F.val (labT T y)+Real.log A.card*F.d (y v) q := by
  have h := F.rkBd (MaxH.pushUpdate T some v none A hA).rkBd fun w => w.elim q y
  have hy:(fun w:Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.mulLeMax _ _ _).trans_eq ?_)
  rw [F.push', F.logCard4, Fintype.card_fin, mul_comm]
  rfl
/-- 用对数控制F.val -/
theorem logBd48 (T:(∀ v, X v) → ℚ) (y y':V → P) (A: ∀ v, Finset (X v)) (hA: ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (labT T y') ≤ F.val (labT T y) + ∑ v, Real.log (A v).card*F.d (y v) (y' v) := by
  have key: ∀ s:Finset V, F.val (labT T (s.piecewise y' y)) ≤
      F.val (labT T y) + ∑ v ∈ s, Real.log (A v).card*F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hvAux ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ hvAux] at this
      rw [piecewise_insert, sum_insert hvAux]
      linarith
  simpa using key univ
/-- 分类得F.d p r≤F.d p q+F.d q r -/
theorem addBd12 (p q r:P):F.d p r ≤ F.d p q+F.d q r := by
  have h := F.move (eqTens (A := Bool) (univ:Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy:Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.univLog3, F.univLog3] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h
/-- 化简得F.d (y u) (y v)≤F.g y -/
theorem insertIffLe (y:V → P) (u v:V):F.d (y u) (y v) ≤ F.g y := F.isEmptyZeroDivLe (by simp [Set.insert_subset_iff])
/-- 化简得F.g y≤∑v,F.d p (y v) -/
theorem sumBd31 (y:V → P) (p:P):F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.logBd48 (eqTens (A := Bool) (univ:Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.const _ (fun _ => p) fun _ _ => rfl, F.univLog3, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h
/-- 分类时用对数控制F.val -/
private theorem addmem (S T:(∀ v, X v) → ℚ) (y:V → P) {b:ℝ} (hS:F.val (labT S y) ≤ b)
    (hT:F.val (labT T y) ≤ b):F.val (labT (S+T) y) ≤ b+F.g y*Real.log 2 := by
  have hu:0 ≤ F.g y*Real.log 2 := mul_nonneg (F.valNonneg17 y) (Real.log_nonneg one_le_two)
  by_cases h1:S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2:T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3:S+T = 0
  · rw [h3, F.zero]; linarith [F.valNonneg3 (labT S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.univLog3 y).le)
/-- 归纳时用对数控制和式 -/
private theorem sumLeLog11 {ι:Type} (T:ι → (∀ v, X v) → ℚ) (y:V → P) {b:ℝ} (hb:0 ≤ b) (m:ℕ)
    (s:Finset ι) (hs:s.card ≤ 2^m) (h: ∀ i ∈ s, F.val (labT (T i) y) ≤ b) :
    F.val (labT (∑ i ∈ s, T i) y) ≤ b+m*(F.g y*Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl:s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, htsAux, ht⟩ := exists_subset_card_eq (show s.card/2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff htsAux]
    refine (F.addmem _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (htsAux hi))).trans_eq ?_
    · rw [card_sdiff_of_subset htsAux]; omega
    · omega
    · push_cast; ring
/-- 证exp对加法次可加 -/
theorem expBd68 (S T:(∀ v, X v) → ℚ) (y:V → P) {G:ℝ} (hG:F.g y ≤ G) (h0:0 < G) (_hS:S ≠ 0)
    (_hT:T ≠ 0):Real.exp (F.val (labT (S+T) y)/G) ≤
      Real.exp (F.val (labT S y)/G)+Real.exp (F.val (labT T y)/G) := by
  have ha := F.valNonneg3 (labT S y)
  have hb := F.valNonneg3 (labT T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.valEqZero786]
  set α := Real.exp (F.val (labT S y)/G) with hα
  set β := Real.exp (F.val (labT T y)/G) with hβ
  have hα1:1 ≤ α := Real.one_le_exp (by positivity)
  have hAddBd15:1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.valNonneg17 y
  refine MulSec.aNonpos (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := PtA.addEqRange3 S T n
  have hpowA:1 ≤ (α+β)^n := one_le_pow₀ (by linarith)
  have hSmEqSr: ∀ k ∈ range (n+1), F.val (labT (W k) y) ≤ G*Real.log ((α+β)^n) := fun k hk => by
    have hC:(1:ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.rkBd (hres k) y).trans ((F.mulLeMax _ _ y).trans (add_le_add_right (F.mulLeMax _ _ y) _))
    rw [F.mvPE, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2:α^k*β^(n-k)*n.choose k ≤ (α+β)^n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α^k*β^(n-k)*n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.sumLeLog11 W y (mul_nonneg h0.le (Real.log_nonneg hpowA)) (Nat.log 2 (n+1)+1) (range (n+1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) hSmEqSr
  have h6Aux:(2:ℝ)^(Nat.log 2 (n+1)+1) ≤ 2*(n+1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n+1)+1 = m at h5 h6Aux
  rw [← hW, F.pow] at h5
  have h7:n*(F.val (labT (S+T) y)/G) ≤ Real.log (2^m)+Real.log ((α+β)^n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr
/-- 归纳时用有限和控制指数 -/
theorem expBd30 {ι:Type} (s:Finset ι) (hs:s.Nonempty) (T:ι → (∀ v, X v) → ℚ) (y:V → P) {G:ℝ}
    (hG:F.g y ≤ G) (h0:0 < G) :
    Real.exp (F.val (labT (∑ i ∈ s, T i) y)/G) ≤ ∑ i ∈ s, Real.exp (F.val (labT (T i) y)/G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1:T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2: ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.expBd68 _ _ y hG h0 h1 h2
/-- 双向比较得F.val (labT T y)=0 -/
private theorem valEqZero1005 (T:(∀ v, X v) → ℚ) {y:V → P} (hg:F.g y = 0):F.val (labT T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.valEqZero786 T y
  have := F.rkBd (RatTens.mvPE T id fun x _ => ⟨x, rfl⟩) y
  rw [F.mvPE, hg, zero_mul] at this
  exact le_antisymm this (F.valNonneg3 _)
/-- 分类时用基数控制和式 -/
theorem infLeHt {ι:Type} [Fintype ι] (T:ι → (∀ v, X v) → ℚ) (y:V → P) {s:ℝ}
    (h: ∀ i, T i ≠ 0 → F.val (labT (T i) y) ≤ s) (h0: ∑ i, T i ≠ 0) :
    F.val (labT (∑ i, T i) y) ≤ s+F.g y*Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs:0 ≤ s := (F.valNonneg3 _).trans (h i₀ hi₀)
  have h': ∀ i, F.val (labT (T i) y) ≤ s := fun i => by
    by_cases hi:T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.valNonneg17 y).eq_or_lt with hg | hg
  · rw [F.valEqZero1005 _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc:(0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.expBd30 univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s/F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith
/-- 分类时用基数控制F.val -/
theorem logBd24 {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type} [∀ i v, Fintype (W i v)]
    (T: ∀ i, (∀ v, W i v) → ℚ) (y:V → P) {s:ℝ} (hs:0 ≤ s) (h: ∀ i, F.val (labT (T i) y) ≤ s) :
    F.val (labT (sumSm T) y) ≤ s+F.g y*Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := sum58 T
  rw [hS]
  by_cases h0: ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.valNonneg17 y) (Real.log_natCast_nonneg _))
  · exact F.infLeHt S y (fun i _ => (F.rkBd (hres i).rkBd y).trans (h i)) h0
/-- 比较val第1参数的影响 -/
theorem isEmptyBdLe {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → V → Type} [∀ i v, Fintype (W i v)]
    (T: ∀ i, (∀ v, W i v) → ℚ) (y:V → P) (i:ι):F.val (labT (T i) y) ≤ F.val (labT (sumSm T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.valEqZero786, F.valEqZero786]
  · exact F.rkBd (MaxH.sub44 T i).rkBd y
/-- 用F.val x+r*N控制F.val -/
theorem logBdLeAdd {x:LabTens P} {N r:ℝ} (hN:x.SuppLE N) (y':x.V → P) (hr:0 ≤ r)
    (h: ∀ v, F.d (x.y v) (y' v) ≤ r):F.val { x with y := y' } ≤ F.val x+r*N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.logBd48 x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr
/-- 改写得F.val x≤r*N -/
theorem mulBd29 {x:LabTens P} {N r:ℝ} (hN:x.SuppLE N) (p:P) (hr:0 ≤ r) (h: ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r*N := by
  have := F.logBdLeAdd (x := labT x.T fun _ => p) hN x.y hr h
  rwa [F.const x.T (fun _ => p) fun _ _ => rfl, zero_add] at this
/-- 由x和y构造comapSm -/
def comapSm (f:Q → P):TensVal Q where
  val x := F.val { x with y := f ∘ x.y }
  zero _y := F.zero _
  mono S T _y := F.mono S T _
  mul S T _y := F.mul S T _
  push h T _y := F.push h T _
  add S T _y := F.add S T _
  const T _y h := F.const T _ fun u v => congrArg f (h u v)
/-- 按定义，将val写作F.val值 -/
@[simp] theorem comapSm14 (f:Q → P) (T:(∀ v, X v) → ℚ) (y:V → Q) :
    (F.comapSm f).val (labT T y) = F.val (labT T (f ∘ y)) := rfl
/-- 推出(F.comapSm f).g y=F.g (f∘y) -/
@[simp] theorem comapSm18 (f:Q → P) (y:V → Q):(F.comapSm f).g y = F.g (f ∘ y) := rfl
/-- 用外延性，将d写作F.d值 -/
@[simp] theorem comapSm4 (f:Q → P) (p q:Q):(F.comapSm f).d p q = F.d (f p) (f q) := by
  have:f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, comapSm18, this]
/-- 推出(F.comapSm f).distLeAdd O -/
theorem distLeAdd.comapSm {O:MemMaxMax} {F:TensVal P} (h:F.distLeAdd O) (f:Q → P):(F.comapSm f).distLeAdd O :=
  fun S T _ => h S T _
/-- 用积定义evalIff -/
def evalIff (c:ℝ) (hc:0 ≤ c):TensVal P where
  val x := c*F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  const T y h := by rw [F.const T y h, mul_zero]
/-- 按定义，把val化为积 -/
@[simp] theorem evalIffEqMul2 (c:ℝ) (hc:0 ≤ c) (x:LabTens P):(F.evalIff c hc).val x = c*F.val x := rfl
/-- 推出(F.evalIff c hc).g y=c*F.g y -/
@[simp] theorem evalIffEqMul7 (c:ℝ) (hc:0 ≤ c) (y:V → P):(F.evalIff c hc).g y = c*F.g y := mul_div_assoc ..
/-- 把d化为积 -/
@[simp] theorem evalIffEqMul (c:ℝ) (hc:0 ≤ c) (p q:P):(F.evalIff c hc).d p q = c*F.d p q := F.evalIffEqMul7 ..
/-- 推出(F.evalIff c hc).distLeAdd O -/
theorem distLeAdd.evalIff {O:MemMaxMax} {F:TensVal P} (h:F.distLeAdd O) (c:ℝ) (hc:0 ≤ c):(F.evalIff c hc).distLeAdd O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc
/-- 选取F满足F.distLeAdd -/
theorem exTendstoConst {ι:Type*} {l:Filter ι} [l.NeBot] (G:ι → TensVal P) (f:LabTens P → ℝ)
    (h: ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F:TensVal P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).distLeAdd O) → F.distLeAdd O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 hT0Aux H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).const T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 hT0Aux H)
/-- 选取F满足F.distLeAdd -/
theorem exTendstoFilter {ι:Type*} (𝒰:Ultrafilter ι) (G:ι → TensVal P)
    (h: ∀ p q, ∃ b, ∀ᶠ i in (𝒰:Filter ι), (G i).d p q ≤ b) :
    ∃ F:TensVal P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰:Filter ι), (G i).distLeAdd O) → F.distLeAdd O := by
  choose b hb using h
  have bdd: ∀ x:LabTens P, ∃ B, ∀ᶠ i in (𝒰:Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).valEqZero786 x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|)*x.logCard3, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).mulBd29 x.univUniv (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim: ∀ x:LabTens P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).valNonneg3 x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := exTendstoConst G f hf
  exact ⟨F, hf, hF⟩
/-- 验证tendstoGt3 -/
theorem tendstoGt3 {ι:Type*} {l:Filter ι} {G:ι → TensVal P} {F:TensVal P}
    (h: ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q:P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _
open Classical in
/-- 按条件分段定义exp40 -/
noncomputable def exp40 (y:V → P) (G:ℝ) (T:MulSec.TensObj ℚ V):ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (labT T.f y)/G)
/-- 把F.exp40化为指数 -/
private theorem exp97 (y:V → P) (G:ℝ) {T:MulSec.TensObj ℚ V} (hT:T.f ≠ 0) :
    F.exp40 y G T = Real.exp (F.val (labT T.f y)/G) := ite_eq_right hT
/-- 按定义证F.exp40为零 -/
private theorem valEqZero1471 (y:V → P) (G:ℝ) {A:Type} [Fintype A] :
    F.exp40 y G (MulSec.mat26 (0:(V → A) → ℚ)) = 0 := ite_eq_left rfl
/-- 逐点得MulSec.smSMon (F.exp40 y G) -/
theorem exp38 [Inhabited V] (y:V → P) {G:ℝ} (hG:F.g y ≤ G) (h0:0 < G):MulSec.smSMon (F.exp40 y G) := by
  have nn: ∀ T, 0 ≤ F.exp40 y G T := fun T => by
    unfold exp40; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le: ∀ T:MulSec.TensObj ℚ V, F.exp40 y G T ≤ Real.exp (F.val (labT T.f y)/G) := fun T => by
    unfold exp40; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.valEqZero1471 y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS:S.f = 0
    · rw [exp40, ite_eq_left hS]; exact nn T
    · rw [F.exp97 y G hS, F.exp97 y G (RatTens.lamNeZero H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.rkBd H y) h0.le)
  · by_cases hS:S = 0
    · rw [hS, zero_add, F.valEqZero1471, zero_add]
    by_cases hT:T = 0
    · rw [hT, add_zero, F.valEqZero1471, add_zero]
    rw [F.exp97 y G (T := MulSec.mat26 S) hS, F.exp97 y G (T := MulSec.mat26 T) hT]
    exact (le _).trans (F.expBd68 S T y hG h0 hS hT)
  · rw [F.exp97 y G (T := 1) PtA.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a/G)) (F.valEqOne y)).trans (by simp)
  · by_cases h:S.f = 0 ∨ T.f = 0
    · have:(S*T).f = 0 := funext fun z => by
        show S.f _*T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [exp40, ite_eq_left this]
      rcases h with h | h <;> simp [exp40, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.exp97 y G hS, F.exp97 y G hT, F.exp97 y G (T := S*T) (valNeZero9 hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl
/-- 逐点，将MulSec.d化为商 -/
theorem exp50 [Inhabited V] (y:V → P) {G:ℝ} (_h0:0 < G) (u v:V) :
    MulSec.d (F.exp40 y G) u v = F.d (y u) (y v)/G := by
  have h:MulSec.aevalId ℚ Bool u v v = eqTens {u, v} := funext fun z => by
    simp [MulSec.aevalId, MulSec.indep5, PtA.ifInsertEq]
  rw [MulSec.d, MulSec.g, h, F.exp97 y G (T := MulSec.mat26 (eqTens {u, v})) (neIffArbitrary _), Real.log_exp,
    F.logCard4, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
/-- 选取F实现F.val x等式 -/
theorem log8 [Fintype P] [DecidableEq P] [Inhabited P] {φ:MulSec.TensObj ℚ P → ℝ} (h:MulSec.smSMon φ) :
    ∃ F:TensVal P, ∀ x:LabTens P, F.val x = Real.log (φ (MulSec.mat26 (APF.push x.y x.T))) := ⟨PtA.logPush h, fun _ => rfl⟩
end TensVal
end APF
end

/- P.M72789 -/
section
open Finset Filter Topology
namespace APF
open AccPow
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O:MemMaxMax} [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {U:(∀ v, Z v) → ℚ}
/-- 由单调性得MemExp O S T -/
theorem MemExp.zX2 (hT:Integral T) (h:RatTens S T):MemExp O S T := by
  obtain ⟨H, h⟩ := h.exCardPosCard
  have hH := zero_le_one.trans h.logBd2
  refine MemExp.depGtConstLe hT (H+expLeY S) fun η hη => (O.constLe 0).mono fun C _ n _ θ => ?_
  have h1:H^n ≤ Real.exp ((H+expLeY S)*n) :=
    (powLeExp2 hH n).trans (by gcongr; linarith [valNonneg35 S])
  have h2:expLeY (tensPow n S) ≤ Real.exp ((H+expLeY S)*n) := (expBd37 n S).trans (by gcongr; linarith)
  exact (((h.rkEqSm n).mono h1).acc2 (fun x => (singleLeAbsNonnegLe _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl
omit [(v : V) → Fintype (X v)] in
/-- 由单调性得MemExp O S U -/
protected theorem MemExp.trans (hU:Integral U) (h:MemExp O S T) (h':MemExp O T U):MemExp O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b:ℝ := (Fintype.card (∀ v, Y v):ℝ) with hb
  have hb0Aux:0 ≤ b := Nat.cast_nonneg _
  refine MemExp.depGtConstLe hU (b+r) fun η hη => ?_
  have hK:1 ≤ 2+η+b := by linarith
  refine (MemMaxMax.ChainValid.mulGt8 (MemMaxMax.ChainValid.depGt (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨short3, h, h'⟩ θ
  obtain ⟨J, hJA, A, e, W, h⟩ := h θ
  have hN:(Fintype.card (∀ v, Fin n → Y v):ℝ) ≤ Real.exp (b*n) := by
    rw [card26, Nat.cast_pow]
    exact powLeExp2 hb0Aux n
  have key := CardAcc.accCard (S' := fun j => card7 (A j) (tensPow n T)) (c := fun j => (2^e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).card7 (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn:(1:ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans short3
  have hMulEqLeMulOfOneLeLeft_25:(n:ℝ) ≤ C*n := le_mul_of_one_le_left n.cast_nonneg hC
  have existsCongr:η*n ≤ η*(C*n) := by gcongr
  have hb':b*n ≤ b*(C*n) := by gcongr
  have hValueNonneg_21:0 ≤ η*n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1:J*(Real.exp (b*n)*Real.exp (-((2+η+b)*C)*n)) ≤
        Real.exp (-((2+η+b)*C*n-η/2*n-b*n)) := by
      refine (mul_le_mul_of_nonneg_right hJA (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact expBd15 (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right hJA (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
omit [(v : V) → Fintype (X v)] [Nonempty V] in
/-- 由单调性得MemExp O (c•S) T -/
theorem MemExp.stepH (h:MemExp O S T) (c:ℚ):MemExp O (c • S) T := by
  refine fun η hη => MemMaxMax.ChainValid.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJA, A, e, W, h⟩ := hn (θ*c^n)
  refine ⟨J, hJA, A, e, W, fun x => ?_⟩
  have:tensPow n (c • S) x = c^n*tensPow n S x := by simp [tensPow, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x
/-- 改写得MemExp O S U -/
theorem MemExp.inlLeRfl2 (hU:Integral U) (h:RatTens S T) (h':MemExp O T U):MemExp O S U := by
  obtain ⟨q, hq, hT⟩ := cNeAbs T
  have hq':(q:ℚ) ≠ 0 := by positivity
  have h1 := RatTens.smul (q:ℚ)⁻¹ ((q:ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (MemExp.zX2 hT (h.trans h1)).trans hU (h'.stepH q)
omit [(v : V) → Fintype (X v)] in
/-- 张量赋值中有MemExp O S U -/
theorem MemExp.zX5 (hU:Integral U) (h:MemExp O S T) (h':RatTens T U):MemExp O S U :=
  h.trans hU (MemExp.zX2 hU h')
omit [(v : V) → Fintype (X v)] [Nonempty V] in
/-- 由单调性传递MemExp条件 -/
protected theorem MemExp.kronMapEqTr (U:(∀ v, Z v) → ℚ) (hU:Integral U) (h:MemExp O S T) :
    MemExp O (tensKron S U) (tensKron T U) := by
  have hu := valNonneg35 U
  refine fun η hη => (MemMaxMax.ChainValid.mulGt8 (h η hη) (K := 1+expLeY U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, hJA, hA⟩ := hn θ
  have h1 := hA.kronMapEqTr (hU.rkEqSm n) fun z => (singleLeAbsNonnegLe _ z).trans (expBd37 n U)
  refine ⟨J, hJA, (h1.rename _ _ (equiv10 n S U) (equiv10 n T U)).mono ?_⟩
  have:expLeY U*n ≤ expLeY U*(C*n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith
omit [(v : V) → Fintype (X v)] in
/-- 推出MemExp O (push f S) (push f T) -/
protected theorem MemExp.push [Fintype V'] [DecidableEq V'] (f:V → V') (h:MemExp O S T) :
    MemExp O (push f S) (push f T) := by
  refine fun η hη => MemMaxMax.ChainValid.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJA, hA⟩ := hn θ
  exact ⟨J, hJA, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩
/-- 用zX2推出MemExp -/
protected theorem MemExp.rkEqSm (h:MemExp O S T) (k:ℕ):MemExp O (tensPow k S) (tensPow k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact MemExp.zX2 (fun _ => ⟨1, by simp [tensPow]⟩) (RatTens.sub' (fun _ _ => Fin.elim0) fun _ => by simp [tensPow])
  have hk':(1:ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (MemMaxMax.ChainValid.evalIff (h (η/k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk:(n:ℝ) ≤ (n*k:ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, hJA, hA⟩ := hn (n*k) (by rwa [one_mul]) θ
  refine ⟨J, hJA.trans_eq ?_, (hA.rename _ _ (mul342 n k S) (mul342 n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr
omit [Nonempty V] in
/-- 化简传递CardAcc条件 -/
private theorem cardAcc2 {l m r:ℕ} {acc J H:ℝ} {T:(∀ v, Y v) → ℚ}
    (h: ∀ θ, CardAcc θ acc J H (tensPow l (tensPow m S)) T) (θ:ℝ) :
    CardAcc θ ((Fintype.card (∀ v, X v):ℝ)^r*acc) ((Fintype.card (∀ v, X v):ℝ)^r*J) H
      (tensPow (l*m+r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := addEqMul11 l m r S
  set a:(∀ v, Fin r → X v) → ∀ v, (Fin (l*m+r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := CardAcc.accCard (θ := θ) (acc := 0) (S := tensPow (l*m+r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v):ℚ))*tensPow l (tensPow m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ*tensPow r S x₀) (fun x => ?_) fun x₀ => (h _).midFldGt (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card26, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, hvAux])]
      simp
/-- 由单调性得MemExp O S T -/
theorem MemExp.univValNonneg (hT:Integral T) (h0:T ≠ 0)
    (h: ∀ η:ℝ, 0 < η → ∃ m J:ℕ, 0 < m ∧ (J:ℝ) ≤ Real.exp (η*m) ∧
      MemExp O (tensPow m S) (tensKron (eqTens (A := Fin J) univ) (tensPow m T))):MemExp O S T := by
  have ht := valNonneg35 T
  refine MemExp.depGtConstLe hT (expLeY T) fun η hη => ?_
  have existsCongr:0 < η/3 := by positivity
  obtain ⟨m, J, hm, hJA, h⟩ := h _ existsCongr
  have hm':(1:ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c:ℝ := (Fintype.card (∀ v, X v):ℝ) with hc
  have hc0:0 ≤ c := Nat.cast_nonneg _
  set N := (c+1)^m with hN
  have inlInr:0 ≤ N := by positivity
  refine ((MemMaxMax.ChainValid.evalIff (h _ existsCongr) (K := 4*m) (by linarith)).depGt
    ((O.constLe N).depGt (O.constLe (N/(η/3))))).mono ?_
  rintro C hC n ⟨⟨short3, h⟩, hNBd4, hCardBd15⟩ θ
  obtain ⟨l, r, hr, rfl⟩: ∃ l r, r < m ∧ n = l*m+r :=
    ⟨n/m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l*m+r with hn
  have hn':(n:ℝ) = l*m+r := by simp [hn]
  have hr':(r:ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0:(0:ℝ) ≤ r := r.cast_nonneg
  have hmC:(m:ℝ) ≤ m*C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl:(n:ℝ) ≤ 2*(l*m) := by linarith
  have hlm:(l:ℝ) ≤ l*m := le_mul_of_one_le_right l.cast_nonneg hm'
  have hcrAux:c^r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have hSumEqZero: ∀ θ, CardAcc θ (Real.exp (-(4*m*C)*l)) (Real.exp (η/3*n)*Real.exp (η/3*n))
      (Real.exp (expLeY T*n)) (tensPow l (tensPow m S)) (tensPow n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1:SignCard θ _ J' (tensPow l (tensPow m S)) (tensKron (eqTens (A := Fin l → Fin J) univ) (tensPow l (tensPow m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [equiv10, Equiv.apply_symm_apply, univUniv2]
    have h2:expLeY (tensPow l (tensPow m T)) ≤ Real.exp (expLeY T*(l*m:ℕ)) := by
      rw [pow108, pow108, ← pow_mul']
      exact powLeExp2 ht _
    have h3:MaxCondL (expLeY T^r) (tensPow l (tensPow m T)) (tensPow n T) := by
      simpa [hn] using (ofIsomorphicEquiv T l m).2.leOneLeRightZeroLeOne (MaxCondL.exEqLeNeIff hT h0 (singleLeAbsNonnegLe T) (Nat.le_add_right _ r))
    refine ((h1.univAcc (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) existsCongr.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg hJA l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (powLeExp2 ht r) (Real.exp_pos _).le
  refine (cardAcc2 hSumEqZero θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hcrAux.trans (hNBd4.trans (expBd9 _))) (Real.exp_pos _).le).trans ?_
    have h1:(n:ℝ) ≤ C*n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2:C*n ≤ C*(2*(l*m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' existsCongr] at hCardBd15
    refine (mul_le_mul_of_nonneg_right (hcrAux.trans (hCardBd15.trans (expBd9 _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
omit [Nonempty V] in
/-- 比较val第1参数的影响 -/
theorem TensVal.distLeAdd.le {P:Type} {F:TensVal P} (hF:F.distLeAdd O) (hT:Integral T) (h0:T ≠ 0) (h:MemExp O S T)
    (hS:Integral S) (hS0:S ≠ 0) (y:V → P):F.val (labT S y) ≤ F.val (labT T y) := hF S T y hS hT hS0 h0 h
end APF
end

/- P.M20026 -/
section
open Finset Filter Topology
namespace APF.SpaceAt
variable {V:Type} {X Y X' Y':V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
/-- 验证张量赋值的RatTens -/
def MvPSg (J:ℕ) (S:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ):Prop :=
  RatTens S (tensKron (eqTens (A := Fin J) univ) T)
omit [∀ v, Fintype (X v)] in
/-- 化简验证RatTens -/
theorem univSub2 {A:Type} [Fintype A] [DecidableEq A] {J:ℕ} (h:Fintype.card A = J) :
    RatTens (eqTens (A := A) (univ:Finset V)) (eqTens (A := Fin J) univ) :=
  RatTens.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [eqTens]
omit [(v : V) → Fintype (X v)] in
/-- 张量赋值中有MvPSg J S T -/
theorem MvPSg.univUnivSub {A:Type} [Fintype A] [DecidableEq A] {J:ℕ} (hA:Fintype.card A = J)
    {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h:RatTens S (tensKron (eqTens (A := A) univ) T)):MvPSg J S T :=
  h.trans ((univSub2 hA).kronMapEqTr (RatTens.reflA T))
omit [(v : V) → Fintype (X' v)] in
/-- 张量赋值中有MvPSg J S' T -/
theorem MvPSg.left {J:ℕ} {S':(∀ v, X' v) → ℚ} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h':RatTens S' S)
    (h:MvPSg J S T):MvPSg J S' T := h'.trans h
omit [(v : V) → Fintype (X v)] in
/-- 张量赋值中有MvPSg J S T' -/
theorem MvPSg.right {J:ℕ} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {T':(∀ v, Y' v) → ℚ} (h:MvPSg J S T)
    (h':RatTens T T'):MvPSg J S T' := h.trans ((RatTens.reflA _).kronMapEqTr h')
omit [(v : V) → Fintype (X v)] [(v : V) → Fintype (X' v)] in
/-- 用sub推出MvPSg -/
protected theorem MvPSg.kronMapEqTr {J J':ℕ} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {S':(∀ v, X' v) → ℚ}
    {T':(∀ v, Y' v) → ℚ} (h:MvPSg J S T) (h':MvPSg J' S' T'):MvPSg (J*J') (tensKron S S') (tensKron T T') := by
  refine MvPSg.univUnivSub (A := Fin J × Fin J') (by simp) ((RatTens.kronMapEqTr h h').trans ?_)
  refine RatTens.trans (T := tensKron (tensKron (eqTens (A := Fin J) univ) (eqTens (A := Fin J') univ)) (tensKron T T')) ?_
    ((ofIsomorphicEquiv6 univ).1.rkBd.kronMapEqTr (RatTens.reflA _))
  exact RatTens.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensKron]; ring
omit [(v : V) → Fintype (X v)] in
/-- 化简传递MvPSg条件 -/
protected theorem MvPSg.rkEqSm {J:ℕ} {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h:MvPSg J S T) (n:ℕ) :
    MvPSg (J^n) (tensPow n S) (tensPow n T) :=
  MvPSg.univUnivSub (A := Fin n → Fin J) (by simp) <| (RatTens.rkEqSm h n).trans <| (ofIsomorphicEquiv2 _ _ n).1.rkBd.trans <|
    (ofIsomorphicEquiv3 univ n).1.rkBd.kronMapEqTr (RatTens.reflA _)
/-- 用sub推出MvPSg -/
theorem MvPSg.card [Nonempty V] (S:(∀ v, X v) → ℚ) {T:(∀ v, Y v) → ℚ} (hT:T ≠ 0) :
    MvPSg (Fintype.card (∀ v, X v)) S T := by
  classical
  refine MvPSg.univUnivSub (A := ∀ v, X v) rfl ((RatTens.mvPE S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one:RatTens (fun _:V → Unit => ∏ _v:V, (1:ℚ)) T := RatTens.prodGt7 (fun _ _ => 1) hT
  refine RatTens.trans (T := tensKron (eqTens (A := ∀ v, X v) univ) fun _:V → Unit => ∏ _v:V, (1:ℚ)) ?_
    ((RatTens.reflA _).kronMapEqTr one)
  exact RatTens.sub' (fun _ a => (a, ())) fun x => by simp [tensKron]
/-- 化简得RatTens S (push id S) -/
theorem push6 (S:(∀ v, X v) → ℚ):RatTens S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact RatTens.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]
/-- 按定义得RatTens (push id S) S -/
theorem pushA9 (S:(∀ v, X v) → ℚ):RatTens (push id S) S := RatTens.sub' (fun v z => z v) fun _ => rfl
/-- 比较φ第1参数的影响 -/
theorem matBd171 [Inhabited V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.val (labT S id) ≤ F.val (labT T id)) {φ:MulSec.TensObj ℚ V → ℝ} (hφ:MulSec.smSMon φ) :
    φ (MulSec.mat26 (push id S)) ≤ φ (MulSec.mat26 (push id T)) := by
  obtain ⟨F, hF⟩ := TensVal.log8 hφ
  have diffExp := h F
  rw [hF, hF] at diffExp
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero h0 (id:V → V))
  have hT := hφ.logBd2 _ t ht
  rcases (hφ.valNonneg3 (MulSec.mat26 (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 diffExp
/-- 选取m控制0 -/
theorem subLeRexp [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.val (labT S id) ≤ F.val (labT T id)) (k:ℕ) :
    ∃ m J:ℕ, 0 < m ∧ J ≤ 2^m ∧ MvPSg J (tensPow (m*k) S) (tensPow (m*k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (valNeZero8 (pushNeZero h0 (id:V → V)) k)
  obtain ⟨m, J, hm, hJA, R, hR, hsum⟩ := MulSec.evalE3 (MulSec.rkEqSm k (push id S)) (MulSec.rkEqSm k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.valNonneg3 _) (matBd171 h0 h hφ) k
  refine ⟨m, J, hm, hJA, ?_⟩
  have evalEqFderiv:MvPSg J (tensPow m (tensPow k (push id S))) (tensPow m (tensPow k (push id T))) := by
    have := RatTens.mprA (S := R) (T := tensPow m (tensPow k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (evalEqFderiv.left ((ofIsomorphicEquiv S m k).1.rkBd.trans (((push6 S).rkEqSm k).rkEqSm m))).right
    ((((pushA9 T).rkEqSm k).rkEqSm m).trans (ofIsomorphicEquiv T m k).2.rkBd)
/-- 张量赋值中传递MvPSg条件 -/
theorem MvPSg.detGtBlocks [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h0:T ≠ 0) {N J:ℕ}
    (h:MvPSg J (tensPow N S) (tensPow N T)) (l r:ℕ) :
    MvPSg (J^l*Fintype.card (∀ v, X v)^r) (tensPow (l*N+r) S) (tensPow (l*N+r) T) :=
  ((((h.rkEqSm l).left (ofIsomorphicEquiv S l N).1.rkBd).right (ofIsomorphicEquiv T l N).2.rkBd).kronMapEqTr ((MvPSg.card S h0).rkEqSm r)).left
    (singleEqMul S _ r).1.rkBd |>.right (singleEqMul T _ r).2.rkBd
/-- 反证时用指数控制(J^l:ℕ):ℝ -/
theorem powLeExp2 {η:ℝ} {k m J l n:ℕ} (hk:1 ≤ η*k) (hJA:J ≤ 2^m) (hn:l*(m*k) ≤ n) :
    ((J^l:ℕ):ℝ) ≤ Real.exp (η*n) := by
  have hη:0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two:(2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hn':(l:ℝ)*(m*k) ≤ n := by exact_mod_cast hn
  calc ((J^l:ℕ):ℝ) ≤ ((2:ℝ)^m)^l := by exact_mod_cast Nat.pow_le_pow_left hJA l
    _ ≤ (Real.exp 1^m)^l := by gcongr
    _ = Real.exp (l*m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η*n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]
/-- 环化简证转换数域证明expBd57 -/
theorem expBd57 [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.val (labT S id) ≤ F.val (labT T id)) {η:ℝ} (hη:0 < η) :
    ∀ᶠ n:ℕ in atTop, ∃ J:ℕ, (J:ℝ) ≤ Real.exp (η*n) ∧ MvPSg J (tensPow n S) (tensPow n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1/(η/2))
  rw [div_le_iff₀' (by positivity)] at hk
  have mvPA:0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, hJA, hcov⟩ := subLeRexp h0 h k
  set c := Fintype.card (∀ v, X v)
  have hrestA: ∀ᶠ n:ℕ in atTop, ((c+1:ℝ)^(m*k)) ≤ Real.exp (η/2*n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [hrestA] with n hn
  have hdivAux:n/(m*k)*(m*k)+n % (m*k) = n := Nat.div_add_mod' n (m*k)
  refine ⟨_, ?_, hdivAux ▸ hcov.detGtBlocks h0 (n/(m*k)) (n % (m*k))⟩
  have h1 := powLeExp2 (l := n/(m*k)) hk hJA (Nat.div_mul_le_self n (m*k))
  have h2:((c^(n % (m*k)):ℕ):ℝ) ≤ (c+1:ℝ)^(m*k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m*k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 mvPA)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η*n = η/2*n+η/2*n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)
end APF.SpaceAt
end

/- P.M46639 -/
section
open Finset
namespace APF.OrderDual
open AccPow
variable {V:Type} {X Y X' Y':V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
omit [(v : V) → Fintype (X v)] in
/-- 构造MaxH所需见证 -/
theorem longMap [Nonempty V] (T:(∀ v, Y v) → ℚ):MaxH (0:(∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [applyMaps]⟩
omit [(v : V) → Fintype (X v)] in
/-- 逐项证求和保持MaxH -/
theorem orderSum {ι:Type} [Fintype ι] [DecidableEq ι] {S:ι → (∀ v, X v) → ℚ} {T:ι → (∀ v, Y v) → ℚ}
    (μ: ∀ v, Y v → ι) (hμ: ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h: ∀ i, MaxH (S i) (T i)) :
    MaxH (∑ i, S i) (∑ i, T i) := by
  refine (MaxH.orderDualA (W := fun _ => Y) h).trans
    (MaxH.midFldGt (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [sum60, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have htermA:sigma3 (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold sigma3
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [htermA]
  by_cases h0:T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast:ℤ → ℚ), Fintype.prod_boole]
omit [(v : V) → Fintype (X v)] [(v : V) → Fintype (X' v)] in
/-- 用sum_le_sum推出CardAcc -/
theorem accGtMul {ι:Type} [Fintype ι] [Nonempty ι] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
    {T':(∀ v, Y' v) → ℚ} {θ acc J H M:ℝ} (h:CardAcc θ acc J H S T) (φ:ι → (∀ v, X' v) → ∀ v, X v)
    (m:ι → (∀ v, X' v) → ℚ) (hm: ∀ i, Integral (m i)) (hM1:1 ≤ M) (hM: ∀ x, ∑ i, |(m i x:ℝ)| ≤ M)
    (hres: ∀ Q:(∀ v, X v) → ℚ, MaxH Q T → MaxH (∑ i, fun x => Q (φ i x)*m i x) T') :
    CardAcc θ (acc*M) J (H*M) (∑ i, fun x => S (φ i x)*m i x) T' := by
  obtain ⟨κ, _, R, c, W, hJA, hR, h⟩ := h
  choose w hw using hm
  have key: ∀ (f:(∀ v, X v) → ℝ) (b:ℝ) (x: ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x)*m i x| ≤ b*M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x)*m i x, c, fun x => ∑ i, W (φ i x)*w i x, hJA,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, hMvPDvd, hZImpl⟩ := (hR k).1
    refine ⟨q, hq, hMvPDvd.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans hMvPDvd) hM1), ?_⟩
    convert hres _ hZImpl using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.logBd2) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]
/-- 用连乘定义expInt -/
def expInt {n:ℕ} (s:Finset (Fin n)) (R:(∀ v, X v) → ℚ) (x: ∀ v, Fin n → X v):ℚ :=
  ∏ i ∈ s, R fun v => x v i
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 逐点，将tensPow展开为有限和 -/
theorem addEqInt (n:ℕ) (S R:(∀ v, X v) → ℚ) :
    tensPow n (S+R) = ∑ s:Finset (Fin n), fun x => expInt s S x*expInt sᶜ R x := by
  funext x
  simp only [tensPow, expInt, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 化简得Integral (expInt s R) -/
theorem intInt {n:ℕ} (s:Finset (Fin n)) {R:(∀ v, X v) → ℚ} (hR:Integral R) :
    Integral (expInt s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [expInt, hr]⟩
/-- 用指数控制和式 -/
theorem expLeExp (n:ℕ) (R:(∀ v, X v) → ℚ) (x: ∀ v, Fin n → X v) :
    ∑ s:Finset (Fin n), |(expInt sᶜ R x:ℝ)| ≤ Real.exp (expLeY R*n) := by
  have h := Fintype.prod_add (fun _:Fin n => (1:ℝ)) fun i => |(R fun v => x v i:ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [expInt, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [singleLeAbsNonnegLe R fun v => x v i, Real.add_one_le_exp (expLeY R)]
/-- 要求存在μ满足各项条件 -/
def OrderDualH (T R:(∀ v, X v) → ℚ):Prop :=
  ∃ μ: ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)
omit [(v : V) → Fintype (Y v)] in
/-- 用外延性证求和保持MaxH -/
theorem OrderDualH.univFilter45 {T R:(∀ v, X v) → ℚ} (h:OrderDualH T R) {n:ℕ} {Q:Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ: ∀ s, MaxH (Q s) fun x => expInt s T x*expInt sᶜ R x):MaxH (∑ s, Q s) (tensPow n (T+R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [addEqInt]
  refine orderSum (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 把expInt化为tensPow -/
theorem expIntE {k n:ℕ} (a:Fin k ↪ Fin n) (S:(∀ v, X v) → ℚ) (x: ∀ v, Fin n → X v) :
    expInt (univ.map a) S x = tensPow k S fun v j => x v (a j) := prod_map ..
/-- 逐项证映射保持MaxH -/
theorem expIntGt {k n:ℕ} (a:Fin k ↪ Fin n) {T:(∀ v, X v) → ℚ} (R:(∀ v, X v) → ℚ)
    {Q:(∀ v, Fin k → X v) → ℚ} (hQ:MaxH Q (tensPow k T)) :
    MaxH (fun x: ∀ v, Fin n → X v => Q (fun v j => x v (a j))*expInt (univ.map a)ᶜ R x)
      fun x => expInt (univ.map a) T x*expInt (univ.map a)ᶜ R x := by
  refine (MaxH.sub' (T := tensKron Q (expInt (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.kronMapEqTr (MaxH.reflA _)).trans (MaxH.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [expIntE, tensKron]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi
/-- 用有限和定义cardBd2 -/
def cardBd2 (n k:ℕ) (S R:(∀ v, X v) → ℚ):(∀ v, Fin n → X v) → ℚ :=
  ∑ s:Finset (Fin n), fun x => expInt s S x*if s.card = k then expInt sᶜ R x else 0
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 逐项，将tensPow展开为有限和 -/
theorem addEqBd (n:ℕ) (S R:(∀ v, X v) → ℚ) (x: ∀ v, Fin n → X v) :
    tensPow n (S+R) x = ∑ k:Fin (n+1), cardBd2 n k S R x := by
  simp only [addEqInt, cardBd2, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs:s.card < n+1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]
/-- 用longMap推出CardAcc -/
theorem OrderDualH.accExp [Nonempty V] {S T R:(∀ v, X v) → ℚ} (h:OrderDualH T R) (hR:Integral R) {n k:ℕ}
    (hk:k ≤ n) {θ acc J H:ℝ} (hA:CardAcc θ acc J H (tensPow k S) (tensPow k T)) :
    CardAcc θ (acc*Real.exp (expLeY R*n)) J (H*Real.exp (expLeY R*n)) (cardBd2 n k S R) (tensPow n (T+R)) := by
  have ha: ∀ s:Finset (Fin n), ∃ a:Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs:s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := accGtMul (T' := tensPow n (T+R)) hA (fun s (x: ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then expInt sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (valNonneg35 R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (expLeExp n R x)) fun Q hQ => h.univFilter45 fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← expIntE, ha s hs]
    · simp
  · split_ifs
    exacts [intInt _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs:s.card = k
    · simpa only [ha s hs, hs, ite_true] using expIntGt (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact longMap _
/-- 构造CardAcc所需见证 -/
theorem cardA56 [Nonempty V] (S:(∀ v, X v) → ℚ) {T:(∀ v, Y v) → ℚ} (hT:Integral T) (h0:T ≠ 0)
    (k:ℕ) (θ:ℝ):CardAcc θ 0 (Fintype.card (∀ v, X v)) (expLeY T^k) S (tensPow k T) := by
  classical
  have honeA:MaxCondL (expLeY T^k) (tensPow 0 T) (tensPow k T) := MaxCondL.exEqLeNeIff hT h0 (singleLeAbsNonnegLe T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ*S x₀, 0, le_rfl,
    fun x₀ => ⟨MaxH.leOneLeRightZeroLeOne ?_ honeA, fun x => ?_⟩, fun x => ?_⟩
  · refine MaxH.midFldGt (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [tensPow, apply_ite (Int.cast:ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := honeA.logBd2
    by_cases hx:x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast:ℚ → ℝ)]
end APF.OrderDual
end

/- P.M59760 -/
section
open Finset
namespace APF
open AccPow
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {O:MemMaxMax}
omit [∀ v, Fintype (X v)] in
/-- 反证得S=0 -/
theorem MemExp.aEqZero {S:(∀ v, X v) → ℚ} (h:MemExp O S (0:(∀ v, Y v) → ℚ)):S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  have hx':(S x:ℝ) ≠ 0 := by exact_mod_cast hx
  obtain ⟨f, -, hf⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (f 1)
  obtain ⟨J, -, C, k, Z, hZImpl⟩ := hf 1 le_rfl (n+1) (hn.trans (by simp)) (1/2/(S x:ℝ)^(n+1))
  have hAevalEqPow:tensPow (n+1) (0:(∀ v, Y v) → ℚ) = 0 := funext fun z => by simp [tensPow]
  have hz := hZImpl fun v _ => x v
  have he:Real.exp (-1*((n+1:ℕ):ℝ)) < 1/2 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show _ ≤ -1 by simp)) ?_
    linarith [Real.exp_neg_one_lt_d9]
  rw [hAevalEqPow] at hz
  simp only [card7, applyMaps, mul_zero, tensPow, prod_const, card_univ, Fintype.card_fin, Rat.cast_pow, Pi.zero_apply,
    Rat.cast_zero, zero_div, sum_const_zero, sub_zero, div_mul_cancel₀ _ (pow_ne_zero _ hx')] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (hz.trans_lt he)
  have h₁':(Z fun v _ => x v) < 1 := by exact_mod_cast (show ((Z fun v _ => x v:ℤ):ℝ) < 1 by linarith)
  have h₂':0 < Z fun v _ => x v := by exact_mod_cast (show (0:ℝ) < (Z fun v _ => x v:ℤ) by linarith)
  omega
namespace OrderDual
variable [Nonempty V]
/-- 选取r满足有界条件 -/
theorem expGt20 {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (hT:Integral T) (h0:T ≠ 0) (h:MemExp O S T) :
    ∃ r:ℝ, ∀ η:ℝ, 0 < η → ∀ L:ℝ, 1 ≤ L → O.ChainValid fun C n => ∀ k ≤ n, ∀ θ:ℝ,
      CardAcc θ (Real.exp (-(L*C)*n)) (Real.exp (η*n)) (Real.exp (r*n)) (tensPow k S) (tensPow k T) := by
  obtain ⟨r, hr, h⟩ := h.approx
  have ht := valNonneg35 T
  refine ⟨r+expLeY T, fun η hη L hL => ?_⟩
  set c:ℝ := (Fintype.card (∀ v, X v):ℝ) with hc
  have hc0:0 ≤ c := Nat.cast_nonneg _
  set K := 1+c/η with hK
  have hK1:1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine (MemMaxMax.ChainValid.evalIff (h η hη) (one_le_mul_of_one_le_of_one_le hK1 hL)).mono ?_
  rintro C hC n ⟨-, h⟩ k hk θ
  have hk':(k:ℝ) ≤ n := Nat.cast_le.2 hk
  have hk0Aux:(0:ℝ) ≤ k := k.cast_nonneg
  rcases le_total (n:ℝ) (K*k) with hn | hn
  · have hn':(n:ℝ) ≤ K*L*k := hn.trans (by gcongr; exact le_mul_of_one_le_right (by linarith) hL)
    refine (h k hn' θ).mono ?_ (by gcongr) (by gcongr; linarith)
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ L*C by positivity)
    rw [Real.exp_le_exp]
    linarith
  · refine (cardA56 _ hT h0 k θ).mono (Real.exp_pos _).le ?_ ((powLeExp2 ht k).trans (by gcongr; linarith))
    rw [card26, Nat.cast_pow]
    refine (powLeExp2 hc0 k).trans (Real.exp_le_exp.2 ?_)
    have h1 := mul_le_mul_of_nonneg_left hn hη.le
    have h2:η*(K*k) = η*k+c*k := by rw [hK]; field_simp
    nlinarith
/-- 由单调性得MemExp O (S+R) (T+R) -/
theorem OrderDualH.exIntH {S T R:(∀ v, X v) → ℚ} (hA:OrderDualH T R) (hT:Integral T) (h0:T ≠ 0) (hR:Integral R)
    (hTR:Integral (T+R)) (h:MemExp O S T):MemExp O (S+R) (T+R) := by
  obtain ⟨r, h⟩ := expGt20 hT h0 h
  have hρ := valNonneg35 R
  refine MemExp.depGtConstLe hTR (r+expLeY R) fun η hη => ?_
  refine ((h _ (half_pos hη) (2+expLeY R) (by linarith)).depGt
    ((O.constLe 1).depGt (O.constLe (2*2/(η/2)^2)))).mono ?_
  rintro C hC n ⟨h, hn1, hn2⟩ θ
  have key := CardAcc.accCard (θ := θ) (acc := 0) (S := tensPow n (S+R)) (W := 0) (S' := fun k:Fin (n+1) => cardBd2 n k S R)
    (c := fun _ => θ) (fun x => by simp [addEqBd, mul_sum])
    fun k => hA.accExp hR (Nat.le_of_lt_succ k.2) (h k (Nat.le_of_lt_succ k.2) θ)
  rw [Fintype.card_fin, zero_add, Nat.cast_add_one] at key
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)).trans ?_
    have h1:(n:ℝ) ≤ C*n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 := mul_le_mul_of_nonneg_left h1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · have h1:(n:ℝ)+1 ≤ Real.exp (η/2*n) := le_trans (by linarith) (mulLeExp (half_pos hη) hn2)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] [Nonempty V] in
/-- 化简证求和保持Integral -/
theorem intgMem {ι:Type} (s:Finset ι) {F:ι → (∀ v, X v) → ℚ} (h: ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := fun x => by
  choose f hf using h
  exact ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- 对s归纳证求和保持MemExp -/
theorem intPiecewise {S T:ι → (∀ v, X v) → ℚ} (μ: ∀ v, X v → Option ι) (hS: ∀ i, Integral (S i))
    (hT: ∀ i, Integral (T i) ∧ T i ≠ 0) (idealMvPowerSeries_4: ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (addMembership: ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h: ∀ i, MemExp O (S i) (T i)) :
    MemExp O (∑ i, S i) (∑ i, T i) := by
  have hint: ∀ (s:Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    unfold piecewise
    split_ifs
    exacts [(hT i).1, hS i]
  have key: ∀ s:Finset ι, MemExp O (∑ i, S i) (∑ i, s.piecewise T S i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact MemExp.zX2 (intgMem _ (hint _)) (by simpa using RatTens.reflA _)
    | insert j s hj ih =>
      refine ih.trans (intgMem _ (hint _)) ?_
      have hrestA: ∑ i ∈ univ.erase j, (insert j s).piecewise T S i = ∑ i ∈ univ.erase j, s.piecewise T S i :=
        sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
      have hnew := intgMem univ (hint (insert j s))
      rw [← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrestA] at hnew
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), piecewise_insert_self, hrestA,
        piecewise_eq_of_notMem _ _ _ hj]
      refine OrderDualH.exIntH ⟨fun v x => μ v x = some j, addMembership j, fun x hx v hvAux => ?_⟩ (hT j).1 (hT j).2
        (intgMem _ (hint s)) hnew (h j)
      rw [Finset.sum_apply] at hx
      obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
      unfold piecewise at hx
      split_ifs at hx
      · exact ne_of_mem_erase hi (Option.some.inj ((addMembership i x hx v).symm.trans hvAux))
      · exact Option.some_ne_none j (hvAux.symm.trans (idealMvPowerSeries_4 i x hx v))
  simpa using key univ
/-- 按条件分段定义rkIffSr -/
def rkIffSr {A:V → Type} (o:Option ι) (g: ∀ v, A v → X v) (S:(∀ v, X v) → ℚ) (z: ∀ v, Option ι × A v):ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0
section
variable {A:V → Type} [∀ v, Fintype (A v)] {o:Option ι} {g: ∀ v, A v → X v} {S:(∀ v, X v) → ℚ}
omit [Nonempty V] [Fintype ι] [(v : V) → Fintype (A v)] in
/-- 化简得MaxH (rkIffSr o g S) S -/
theorem applyCast2:MaxH (rkIffSr o g S) S :=
  MaxH.midFldGt (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp [rkIffSr, apply_ite (Int.cast:ℤ → ℚ), Fintype.prod_boole]
omit [DecidableEq V] [(v : V) → Fintype (X v)] [Nonempty V] [Fintype ι] [(v : V) → Fintype (A v)] in
/-- 反证得(z v).1=o -/
theorem oId2 {z: ∀ v, Option ι × A v} (h:rkIffSr o g S z ≠ 0) (v:V):(z v).1 = o :=
  by_contra fun hvAux => h (ite_eq_right fun hallAux => hvAux (hallAux v))
omit [DecidableEq V] [(v : V) → Fintype (X v)] [Nonempty V] [Fintype ι] [(v : V) → Fintype (A v)] in
/-- 按定义求rkIffSr的值 -/
theorem iteEqLeftGt (a: ∀ v, A v):rkIffSr o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  ite_eq_left fun _ => rfl
end
/-- 化简证求和保持MemExp -/
theorem intIsEmptyNonemp {W:ι → V → Type} [∀ i v, Fintype (W i v)] {S:ι → (∀ v, X v) → ℚ}
    {T: ∀ i, (∀ v, W i v) → ℚ} (hS: ∀ i, Integral (S i)) (hT: ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h: ∀ i, MemExp O (S i) (T i)):MemExp O (∑ i, S i) (sumSm T) := by
  have hD:Integral (sumSm T) := Integral.sumSm fun i => (hT i).1
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact MemExp.zX2 hD ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  choose w₀ _ using fun i => Function.ne_iff.1 (hT i).2
  let S':ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => rkIffSr none (fun _ a => a.1) (S i)
  let T':ι → (∀ v, Option ι × X v × ∀ i, W i v) → ℚ := fun i => rkIffSr (some i) (fun _ a => a.2 i) (T i)
  have hT': ∀ i, Integral (T' i) := fun i => applyCast2.valLeMul (hT i).1
  have back: ∀ i, RatTens (T i) (T' i) := fun i =>
    RatTens.sub' (fun v y => (some i, x₀ v, Function.update (fun j => w₀ j v) i y)) fun y => by
      simp only [T', iteEqLeftGt, Function.update_self]
  have main:MemExp O (∑ i, S' i) (∑ i, T' i) :=
    intPiecewise (fun _ z => z.1) (fun i => applyCast2.valLeMul (hS i))
      (fun i => ⟨hT' i, (back i).lamNeZero (hT i).2⟩) (fun _ _ => oId2) (fun _ _ => oId2)
      fun i => ((h i).zX5 (hT' i) (back i)).inlLeRfl2 (hT' i) applyCast2.rkBd
  refine (main.zX5 hD (RatTens.orderDualA fun i => applyCast2.rkBd)).inlLeRfl2 hD ?_
  refine RatTens.sub' (fun v x => (none, x, fun j => w₀ j v)) fun x => ?_
  simp only [Finset.sum_apply, S', iteEqLeftGt]
/-- 改写证求和保持MemExp -/
theorem comapHq {W:ι → V → Type} [∀ i v, Fintype (W i v)] {S:ι → (∀ v, X v) → ℚ}
    {T: ∀ i, (∀ v, W i v) → ℚ} (hT: ∀ i, Integral (T i) ∧ T i ≠ 0) (h: ∀ i, MemExp O (S i) (T i)) :
    MemExp O (∑ i, S i) (sumSm T) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨q, hq, hS⟩ := cNeAbs (comap2 u S)
  have hq':(q:ℚ) ≠ 0 := by positivity
  have := (intIsEmptyNonemp (S := fun i => (q:ℚ) • S i) (fun i x => hS fun v => (x v, i)) hT
    fun i => (h i).stepH q).stepH (q:ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ hq'] at this
/-- 用sum_congr推出MemExp -/
theorem exIntH {S S':(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {J J':ℕ} (hT:Integral T) (h0:T ≠ 0)
    (h:MemExp O S (tensKron (eqTens (A := Fin J) univ) T)) (h':MemExp O S' (tensKron (eqTens (A := Fin J') univ) T)) :
    MemExp O (S+S') (tensKron (eqTens (A := Fin (J+J')) univ) T) := by
  have zero: ∀ {R:(∀ v, X v) → ℚ}, MemExp O R (tensKron (eqTens (A := Fin 0) univ) T) → R = 0 := fun hR =>
    MemExp.aEqZero (Subsingleton.elim (tensKron (eqTens (A := Fin 0) univ) T) 0 ▸ hR)
  rcases J with _ | J
  · rwa [zero h, zero_add, zero_add]
  rcases J' with _ | J'
  · rwa [zero h', add_zero S]
  let A:Bool → Type := fun b => Fin (cond b J J'+1)
  have hsum := comapHq (S := fun b => cond b S S') (T := fun b => tensKron (eqTens (A := A b) univ) T)
    (fun b => ⟨(intAux2 _).kronMapEqTr hT, valNeZero9 (neIffArbitrary _) h0⟩) (by rintro (_ | _); exacts [h', h])
  rw [Fintype.sum_bool] at hsum
  refine hsum.zX5 ((intAux2 _).kronMapEqTr hT) (MaxH.rkBd ?_)
  obtain ⟨D, hD, hres⟩ := sum58 fun b => tensKron (eqTens (A := A b) (univ:Finset V)) T
  choose R hR hRT using fun b => (hres b).exSpanUniv
  have hsplit:sumSm (fun b => tensKron (eqTens (A := A b) (univ:Finset V)) T) = ∑ p:Σ b, A b, R p.1 p.2 := by
    rw [hD, Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR b
  rw [hsplit]
  exact (MaxH.mprA fun p:Σ b, A b => hRT p.1 p.2).trans ((embCardLe univ (by simp [A])).kronMapEqTr (MaxH.reflA T))
end OrderDual
end APF
end

/- P.M83509 -/
section
open Finset
namespace APF.OrderDual
open MulSec (Cone TensObj mat26 ProjVarsCond2 smSMon coneCard)
/-- 选取f控制乘l的积 -/
theorem mul854 {M:Type*} [Mul M] [One M] {c:M → ℝ} {C:Set (M → ℝ)} (hC:Cone c C) (S T:M) {l:ℝ}
    (hl:0 ≤ l) (p:ℕ → M → ℝ) (hp: ∀ m, p m ∈ C) (h1: ∀ m, 1 ≤ p (m+1) 1)
    (step: ∀ m W, l*p (m+1) (T*W) ≤ p m (S*W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l*f (T*W) ≤ f (S*W) := by
  have nn: ∀ m W, 0 ≤ p m W := fun m W => (hC.valLePow _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.mvPIffHyperfilter {r | ∃ W, r = (l, T*W, 1, S*W)} (fun r => l*p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
    have hB:(N:ℝ) ≤ (∑ m ∈ range (N+1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_:m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.mprA p hp (N+1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have existsSmall := sum_le_sum fun m (_:m ∈ range N) => step m W
    have hENNRealGt:1 ≤ ε*(∑ m ∈ range (N+1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have hOneBd24 := mul_le_mul_of_nonneg_left hENNRealGt (mul_nonneg hl (nn 0 (T*W)))
    generalize (∑ m ∈ range (N+1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S*W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩
variable {V:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O:MemMaxMax}
/-- 用下确界定义ν -/
noncomputable def ν (O:MemMaxMax) (B:(∀ v, Y v) → ℚ) (U:TensObj ℚ V):ℝ :=
  (sInf {J:ℕ | MemExp O U.f (tensKron (eqTens (A := Fin J) univ) B)}:ℕ)
variable [Inhabited V] {B:(∀ v, Y v) → ℚ}
omit [Inhabited V] in
/-- 张量赋值中有ν O B U≤J -/
theorem dimBd7 {U:TensObj ℚ V} {J:ℕ} (h:MemExp O U.f (tensKron (eqTens (A := Fin J) univ) B)):ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)
/-- 选取J满足MemExp -/
theorem exUnivInfMem (hB:Integral B) (h0:B ≠ 0) (U:TensObj ℚ V) :
    ∃ J:ℕ, ν O B U = J ∧ MemExp O U.f (tensKron (eqTens (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J:ℕ | MemExp O U.f (tensKron (eqTens (A := Fin J) univ) B)})
    ⟨_, MemExp.zX2 ((intAux2 _).kronMapEqTr hB) (SpaceAt.MvPSg.card U.f h0)⟩⟩
/-- 双向比较得ProjVarsCond2 (ν O B) -/
theorem monoRBd (hB:Integral B) (h0:B ≠ 0):ProjVarsCond2 (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := exUnivInfMem (O := O) hB h0 U
    exact e ▸ dimBd7 (hU.inlLeRfl2 ((intAux2 _).kronMapEqTr hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := exUnivInfMem (O := O) hB h0 (mat26 F)
    obtain ⟨J', e', hG⟩ := exUnivInfMem (O := O) hB h0 (mat26 G)
    rw [e, e', ← Nat.cast_add]
    exact dimBd7 (exIntH hB h0 hF hG)
  zero A _ := le_antisymm
    ((dimBd7 (J := 0) (MemExp.zX2 ((intAux2 _).kronMapEqTr hB) (longMap _).rkBd)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)
/-- 改写得MemExp O (tensKron S U) B -/
theorem backSmul {X':V → Type} [∀ v, Fintype (X' v)] {S:(∀ v, X v) → ℚ} {T:(∀ v, X' v) → ℚ}
    {U:(∀ v, Z v) → ℚ} (hB:Integral B) (h:MemExp O S T) (h':MemExp O (tensKron T U) B):MemExp O (tensKron S U) B := by
  obtain ⟨q, hq, hU⟩ := cNeAbs U
  have back := RatTens.smul (q:ℚ)⁻¹ ((q:ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.kronMapEqTr _ hU).trans hB (h'.inlLeRfl2 hB ((RatTens.reflA T).kronMapEqTr (RatTens.smul _ U)))).inlLeRfl2 hB ((RatTens.reflA S).kronMapEqTr back)
/-- 用条件集定义orderDual2 -/
def orderDual2 (O:MemMaxMax) (V:Type) [Fintype V] [DecidableEq V]:Set (ℝ × TensObj ℚ V × ℝ × TensObj ℚ V) :=
  {r | ∃ S T:TensObj ℚ V, MemExp O S.f T.f ∧ r = (1, S, 1, T)}
/-- 用积控制乘r.1的积 -/
theorem mulBd140 (hB:Integral B) (h0:B ≠ 0) :
    ∀ r ∈ orderDual2 O V, ∀ U, r.1*ν O B (r.2.1*U) ≤ r.2.2.1*ν O B (r.2.2.2*U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := exUnivInfMem (O := O) hB h0 (T*U)
  rw [one_mul, one_mul, e]
  exact dimBd7 (backSmul ((intAux2 _).kronMapEqTr hB) h hU)
/-- 化简证环化简比较ν的取值 -/
theorem matBd168 {A A':Type} [Fintype A] [Fintype A'] (S:(V → A) → ℚ) {T:(V → A') → ℚ} (hT:Integral T)
    (h0:T ≠ 0) (m:ℕ) (W:TensObj ℚ V) :
    ν O (tensPow (m+1) T) (mat26 (tensPow (m+1) S)*(mat26 T*W)) ≤ ν O (tensPow m T) (mat26 (tensPow m S)*(mat26 S*W)) := by
  obtain ⟨J, e, h⟩ := exUnivInfMem (O := O) (hT.rkEqSm m) (valNeZero8 h0 m) (mat26 (tensPow m S)*(mat26 S*W))
  have hint := (intAux2 (A := Fin J) univ).kronMapEqTr (hT.rkEqSm (m+1))
  rw [e]
  refine dimBd7 (((h.kronMapEqTr T hT).zX5 hint ?_).inlLeRfl2 hint ?_)
  · exact (ofIsomorphicEquiv4 ..).1.rkBd.trans ((RatTens.reflA _).kronMapEqTr
      (((RatTens.reflA _).kronMapEqTr (single10 T).2.rkBd).trans (singleEqMul T m 1).2.rkBd))
  · refine RatTens.sub' (S := tensKron (tensPow (m+1) S) (tensKron T W.f)) (T := tensKron (tensKron (tensPow m S) (tensKron S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensKron, tensPow, Fin.prod_univ_succ, Fin.tail]
    ring
/-- 选取函数φ控制φ S' -/
theorem exExpMat {A A':Type} [Fintype A] [Fintype A'] {S:(V → A) → ℚ} {T:(V → A') → ℚ} (hT:Integral T)
    (h0:T ≠ 0) (h: ¬MemExp O S T) :
    ∃ φ:TensObj ℚ V → ℝ, smSMon φ ∧ φ (mat26 T) < φ (mat26 S) ∧ ∀ S' T':TensObj ℚ V, MemExp O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hfarAux⟩: ∃ η:ℝ, 0 < η ∧ ∀ m J:ℕ, 0 < m → (J:ℝ) ≤ Real.exp (η*m) →
      ¬MemExp O (tensPow m S) (tensKron (eqTens (A := Fin J) univ) (tensPow m T)) := by
    by_contra! hcon
    exact h (MemExp.univValNonneg hT h0 hcon)
  have hl:1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => monoRBd (O := O) (hT.rkEqSm m) (valNeZero8 h0 m)
  have hC := (coneCard (K := ℚ) (V := V)).evRange (orderDual2 O V)
  obtain ⟨f, hf, f1, hR⟩ := mul854 hC (mat26 S) (mat26 T) (Real.exp_pos η).le
    (fun m => (Real.exp η^m)⁻¹ • fun W => ν O (tensPow m T) (mat26 (tensPow m S)*W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, mulBd140 (hT.rkEqSm m) (valNeZero8 h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, hJA⟩ := exUnivInfMem (O := O) (hT.rkEqSm (m+1)) (valNeZero8 h0 _) (mat26 (tensPow (m+1) S))
      rw [Pi.smul_apply, smul_eq_mul, coneCard.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => hfarAux _ J m.succ_pos hc hJA)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η*(Real.exp η^(m+1))⁻¹ = (Real.exp η^m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (matBd168 S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := ProjVarsCond2.eval2 hf.1 f1 (insert (Real.exp η, mat26 T, 1, mat26 S) (orderDual2 O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.logBd2 T t ht
  have h2:Real.exp η*φ (mat26 T) ≤ 1*φ (mat26 S) := H _ (.inl rfl)
  nlinarith
/-- 选取F满足F.distLeAdd -/
theorem logE14 {φ:TensObj ℚ V → ℝ} (hφ:smSMon φ) (hmodAux: ∀ S T:TensObj ℚ V, MemExp O S.f T.f → φ S ≤ φ T) :
    ∃ F:TensVal V, F.distLeAdd O ∧ ∀ x:LabTens V, F.val x = Real.log (φ (mat26 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensVal.log8 hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.const S y fun v => isEmptyElim v, F.const T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.logBd2 _ t ht)) (hmodAux _ _ (h.push y))
/-- 反证得MemExp O S T -/
theorem h0Push {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (hT:Integral T) (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.distLeAdd O → F.val (labT S id) ≤ F.val (labT T id)):MemExp O S T := by
  by_contra hcon
  have h0Aux := pushNeZero h0 (id:V → V)
  obtain ⟨φ, hφ, hlt, hmodAux⟩ := exExpMat (O := O) (S := push id S) (hT.push id) h0Aux fun H =>
    hcon ((H.zX5 hT (SpaceAt.pushA9 T)).inlLeRfl2 hT (SpaceAt.push6 S))
  obtain ⟨F, hF, hvalAux⟩ := logE14 hφ hmodAux
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0Aux
  have hle := h F hF
  rw [hvalAux, hvalAux] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.logBd2 _ t ht)) hlt))
end APF.OrderDual
end

/- P.M13026 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 化简验证InrInlCarrier -/
theorem cardinalLeMvP:PolyMvP7 := by
  intro L σ _ _ v hvAux
  have h := hvAux.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h
end Arithmetic.WittVan
end
end
