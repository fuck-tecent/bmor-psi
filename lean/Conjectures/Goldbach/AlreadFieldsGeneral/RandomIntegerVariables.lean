import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M67268 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ : Type}
namespace ExpDep
end ExpDep
/-- 改写后证明差的上界。 -/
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

/- P.M02194 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 给出MulAction的实例。 -/
instance : MulAction ProjVarsAux smVarieties where
  smul g Z i := moveVar (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- 逐点定义coeffEqSupp。 -/
abbrev coeffEqSupp (u : ℕ → ℕ) : unifOnA := fun i => (u i : ℤ)
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 取mvPIffHyperfilter为limUnder (R.U : Filter ℕ) f。 -/
noncomputable def mvPIffHyperfilter (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
/-- 要求商恒等式。 -/
def FilterRealCond (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
/-- 要求R.FilterRealCond。 -/
def RealCond_2 (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | Z i ω ≠ Z' i ω}
/-- 要求R.FilterRealCond。 -/
def SameLaw {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (prodMes.map fun ω α => Z' α i ω)
/-- 逐点定义logLeRk2。 -/
noncomputable def logLeRk2 (z : ℕ → ℝ) : ℝ := R.mvPIffHyperfilter fun i => z i / R.J i
/-- 要求in等条件同时成立。 -/
def FilterLogCond (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
/-- 要求Loc等条件同时成立。 -/
def LocMeasureCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLogCond (z α)) ∧
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i))
/-- 要求R.LocMeasureCond_2。 -/
def MesUnif (Z : smVarieties) (z : ℕ → ℝ) : Prop := R.LocMeasureCond_2 (fun _ : Unit => Z) fun _ => z
/-- 要求R.FilterRealCond。 -/
def MeasureUniformOnCond_3 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (Q : σ → ℕ → ℕ) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
/-- 要求所需的C存在。 -/
def FilterExp2 (u : unifOnA) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
/-- 要求R.FilterRealCond。 -/
def BelowA (Y : smVarieties) (N : ℕ → ℝ) : Prop := R.FilterRealCond fun i => prodMes.real {ω | N i < |(Y i ω : ℝ)|}
/-- 用幂运算定义subA。 -/
noncomputable def subA (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
/-- 由比值定义ncardCard。 -/
noncomputable def ncardCard (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.subA i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.subA i).card
/-- 化简后证明Tendsto。 -/
theorem tendstoNcardCard_2 : Tendsto (R.ncardCard Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [ncardCard]
/-- 由squeeze_zero推出Tendsto。 -/
theorem tendstoNcardCard_3 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.subA i).finite_toSet.subset fun P hP => hP.1)
/-- 用外延性验证Tendsto。 -/
theorem tendstoNcardCard {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.ncardCard (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.subA i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.subA i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.subA i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold ncardCard
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
/-- 由Tendsto构造algMapGt。 -/
def algMapGt : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendstoNcardCard_2
  sets_of_superset := R.tendstoNcardCard_3
  inter_sets := R.tendstoNcardCard
/-- 逐点定义filterPrimes。 -/
def filterPrimes : Filter (ℕ × Nat.Primes) := R.algMapGt.comap fun p => (p.1, p.2.1)
/-- 要求幂恒等式。 -/
def MeasureUniformOnCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) : Prop :=
  (fun p : ℕ × ℕ => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.algMapGt]
    fun p => 1 / R.J p.1
/-- 要求R.FilterRealCond。 -/
def ProdRealCond {τ : Type} [Fintype τ] (Z : smVarieties) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω))
/-- 要求R.FilterRealCond。 -/
def RealZMODCond (Q : ℕ → ℕ) (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
/-- 要求该结论。 -/
def subfieldAux_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.FilterExp2 (coeffEqSupp (Q α))) →
    (∀ α, Q α = 1 ∨ R.logLeRk2 (fun i => Real.log (Q α i)) < t α) → R.MeasureUniformOnCond_3 Z Q
/-- 要求in等条件同时成立。 -/
def FilterPrimesPrimes {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties)
    (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => eventProb fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterPrimes]
      fun p => 1 / R.J p.1
/-- 要求所需的g存在。 -/
def ProjectiveVarietiesPairwiseCond {ι : Type} (H : ι → Set ProjVarsAux) : Prop :=
  ∃ (g : ProjVarsAux) (I : ι → ℕ → Finset MAI), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : sgEquiv).1 ω m = ω m}
end UFTopUnif
end APF.Ultralimits
end

/- P.M66599 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.ArHeights6
section Pi
variable {α : Type} [MeasurableSpace α] {σ τ : Type} [Fintype σ] [Fintype τ]
  (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
/-- 由Unit推出Measure.pi恒等式。 -/
theorem measureEq_23 (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν :=
  (measurePreserving_eval (fun _ : Unit => ν) ()).map_eq
/-- 由Unit推出ν.map恒等式。 -/
theorem measureEq_20 (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν :=
  (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi
section Box
end Box
end APF.Ultralimits.ArHeights6
end

/- P.M60024 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section IsCMCondUniformBoundsCond
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
end IsCMCondUniformBoundsCond
/-- 由hω推出prodMes.real的上界。 -/
theorem realBound_5 {σ : Type} [Fintype σ] (Z Z' : σ → MSS → ℤ) :
    prodMes.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, prodMes.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)
open Classical in
/-- 分情形证明prodMes.map恒等式。 -/
private theorem measureEq_46 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : MSS → ∀ β, ArHeights6.box (w β)} (hE : LocU E) :
    prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := msA (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx : ∀ β, x β ∈ ArHeights6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
/-- 化简后证明所需的W存在。 -/
private theorem locEqMeasure {σ τ : Type} [Fintype σ] [Fintype τ] {Z : MSS → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → MSS → ℤ, (∀ β, Loc (W β)) ∧ (prodMes.map (fun ω β => W β ω) = Measure.pi fun β => mes4 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z prodMes := by
  classical
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, hE, hi⟩ := ResGeo.isRatLeSqrt (∀ β, ArHeights6.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), measureEq_46 hE, indepFunA ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e
namespace UFTopUnif
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 由R.hJA.mono_left推出Tendsto。 -/
theorem tendstoFilter : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJA.mono_left R.hU
/-- 由hx推出Tendsto。 -/
theorem tendstoFilter_2 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.mvPIffHyperfilter f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
/-- 由h.limUnder_eq推出R.mvPIffHyperfilter恒等式。 -/
theorem limsupReal {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.mvPIffHyperfilter f = x := h.limUnder_eq
/-- 沿滤子验证Tendsto等条件同时成立。 -/
private theorem tendstoMemIcc {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) ∧ 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendstoFilter.eventually_gt_atTop 0] with i a b hJA
    exact ⟨div_nonneg a hJA.le, (div_le_iff₀ hJA).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
    tendstoFilter_2 (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩
/-- 由h.1.mono推出该量非负。 -/
theorem FilterLogCond.valNonneg3 {z} (h : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
/-- 由tendstoMemIcc推出Tendsto。 -/
theorem FilterLogCond.tendstoGtTop5 {z} (h : R.FilterLogCond z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
  (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).1
/-- 由tendstoMemIcc推出R.logLeRk2非负。 -/
theorem FilterLogCond.valueNonneg_55 {z} (h : R.FilterLogCond z) : 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z < 2 :=
  ⟨(tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.1,
    (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
/-- 由线性关系推出R.FilterLogCond等条件同时成立。 -/
theorem tEq_2 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLogCond z ∧ R.logLeRk2 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, limsupReal h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendstoFilter.eventually_gt_atTop 0]
    with i hi hJA
  exact ((div_lt_iff₀ hJA).1 hi).le
/-- 沿滤子验证所需的C存在。 -/
private theorem FilterExp2.filterNonneg {u : unifOnA} (h : R.FilterExp2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJA
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJA))
/-- 沿滤子验证Tendsto等条件同时成立。 -/
theorem FilterExp2.filterGtLog {u : ℕ → ℕ} (h : R.FilterExp2 (coeffEqSupp u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (u i) := by
  obtain ⟨C, hC0Aux, hC⟩ := h.filterNonneg
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJA
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hC0Aux hJA
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendstoMemIcc (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
/-- 由多项式不等式推出R.FilterExp2。 -/
theorem FilterExp2.add {u v : unifOnA} (h : R.FilterExp2 u) (h' : R.FilterExp2 v) : R.FilterExp2 (u + v) := by
  obtain ⟨C, hC0Aux, hC⟩ := h.filterNonneg
  obtain ⟨D, hD0, hD⟩ := h'.filterNonneg
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendstoFilter.eventually_ge_atTop 1] with i hu hvAux hJA
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
/-- 借助单调性证明R.FilterExp2。 -/
theorem FilterExp2.mul {u v : unifOnA} (h : R.FilterExp2 u) (h' : R.FilterExp2 v) : R.FilterExp2 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hvAux
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
/-- 化简后证明R.FilterExp2。 -/
theorem FilterExp2.exAlgClos {u : unifOnA} (h : R.FilterExp2 u) : R.FilterExp2 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
/-- 由线性关系推出R.FilterExp2。 -/
theorem cGt (c : ℤ) : R.FilterExp2 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendstoFilter.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]
/-- 由isBigO_zero推出R.FilterRealCond。 -/
theorem zeroGt : R.FilterRealCond fun _ => 0 := isBigO_zero _ _
/-- 由IsBigO.add推出R.FilterRealCond。 -/
theorem FilterRealCond.add {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (h' : R.FilterRealCond δ') : R.FilterRealCond fun i => δ i + δ' i := IsBigO.add h h'
/-- 由const_mul_left推出R.FilterRealCond。 -/
theorem FilterRealCond.algMapA6 {δ : ℕ → ℝ} (h : R.FilterRealCond δ) (c : ℝ) : R.FilterRealCond fun i => c * δ i := IsBigO.const_mul_left h c
/-- 由IsBigO.fun_sum推出R.FilterRealCond。 -/
theorem FilterRealCond.mprA {δ : σ → ℕ → ℝ} (h : ∀ α, R.FilterRealCond (δ α)) : R.FilterRealCond fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
/-- 沿滤子验证R.FilterRealCond。 -/
theorem FilterRealCond.mono' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.FilterRealCond δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
/-- 由h.mono'推出R.FilterRealCond。 -/
theorem FilterRealCond.mono {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.FilterRealCond δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
/-- 由定义得R.FilterRealCond。 -/
theorem FilterRealCond.congr' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.FilterRealCond δ' :=
  IsBigO.congr' h e EventuallyEq.rfl
/-- 化简后证明R.RealCond_2。 -/
theorem RealCond_2.reflA (Z : smVarieties) : R.RealCond_2 Z Z := by simpa [RealCond_2] using zeroGt
/-- 化简后证明R.RealCond_2。 -/
theorem RealCond_2.symm {Z Z'} (h : R.RealCond_2 Z Z') : R.RealCond_2 Z' Z := by simpa only [RealCond_2, ne_comm] using h
/-- 由mprA推出R.RealCond_2。 -/
theorem RealCond_2.comp {Z Z' : σ → smVarieties} (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.RealCond_2 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (FilterRealCond.mprA h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono (s₂ := {ω | (fun α => Z α i ω) ≠ fun α => Z' α i ω}) fun _ hω hc => hω (congrArg (f i) hc)) (realBound_5 (Z · i) (Z' · i))
/-- 由congr'推出R.SameLaw。 -/
theorem SameLaw.symm {Z Z' : σ → smVarieties} (h : R.SameLaw Z Z') : R.SameLaw Z' Z :=
  FilterRealCond.congr' h (Eventually.of_forall fun _ => absMesEq _ _)
/-- 由mprA推出R.SameLaw。 -/
theorem monoValueNonneg_3 {Z Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) : R.SameLaw Z Z' :=
  (FilterRealCond.mprA h).mono (fun _ => valNonneg27 _ _) fun i =>
    (realBd3 (ResGeo.Loc.prodSubms (l · i)) (ResGeo.Loc.prodSubms (l' · i))).trans (realBound_5 (Z · i) (Z' · i))
/-- 改写后证明R.SameLaw。 -/
theorem zeroGtCongrGt {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) : R.SameLaw (fun α => g • Z α) Z := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := prodMes) (msGt2 (l · i)) (msSm (g i)⁻¹)
  rw [mesEqInfPiEq] at h
  rw [h]
  exact (valEqZero39 _).symm
/-- 由l'推出R.LocMeasureCond_2。 -/
theorem LocMeasureCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.LocMeasureCond_2 Z' z :=
  ⟨l', h.2.1, (FilterRealCond.add hl.symm h.2.2).mono (fun _ => valNonneg27 _ _) fun _ => addBd17 _ _ _⟩
/-- 由add推出R.SameLaw。 -/
theorem LocMeasureCond_2.monoNonneg {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 Z' z) : R.SameLaw Z Z' :=
  (FilterRealCond.add h.2.2 h'.2.2).mono (fun _ => valNonneg27 _ _) fun _ =>
    (addBd17 _ _ _).trans_eq (congrArg _ (absMesEq _ _))
/-- 由h.1推出R.LocMeasureCond_2。 -/
theorem LocMeasureCond_2.smul {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (g : ProjVarsAux) : R.LocMeasureCond_2 (fun α => g • Z α) z :=
  h.monoValueNonneg_2 (fun α i => (h.1 α i).locA (g i)) (zeroGtCongrGt h.1 g).symm
/-- 由mono推出R.FilterRealCond。 -/
theorem LocMeasureCond_2.measureGt_2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => mes4 (z α i)).map (F i)) := by
  refine FilterRealCond.mono h.2.2 (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (msGt2 (h.1 · i))] at this
/-- 化简后证明R.LocMeasureCond_2。 -/
theorem LocMeasureCond_2.comp {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (e : τ ↪ σ) : R.LocMeasureCond_2 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ArHeights6.mes11, Function.comp_apply] using h.measureGt_2 fun _ x β => x (e β)⟩
/-- 由定义得R.MesUnif。 -/
theorem LocMeasureCond_2.addGtLog {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) : R.MesUnif (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩
/-- 化简后证明R.FilterRealCond。 -/
theorem MesUnif.measureGt {Z z} (h : R.MesUnif Z z) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
  simpa only [ArHeights6.measureEq_23] using LocMeasureCond_2.measureGt_2 h fun _ x => x ()
/-- 由hz推出R.MesUnif。 -/
theorem monoValueNonneg_4 {Z : smVarieties} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLogCond z)
    (h : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i))) : R.MesUnif Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => valNonneg27 _ _) fun i => ?_⟩
  have := ciSupLeApplyLe (prodMes.map (Z i)) (mes4 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (msA (l i)), ArHeights6.measureEq_20] at this
/-- 改写后证明R.BelowA。 -/
theorem MesUnif.finEqRk {Z z} (h : R.MesUnif Z z) : R.BelowA Z fun i => Real.exp (z i) := by
  refine h.measureGt.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := realBd (prodMes.map (Z i)) (mes4 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (msA (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 改写后证明R.ProdRealCond。 -/
theorem LocMeasureCond_2.measureGtMono {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ProdRealCond (Z α) (Z ∘ e) := by
  have h₀ := h.measureGt_2 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measureGt_2 fun _ x => x α
  have h₂ := h.measureGt_2 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => valNonneg27 _ _) fun i => (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  rw [ArHeights6.mes18 _ α e he, absMesEq]
  exact prodLeAdd _ _ _ _
/-- 由mono推出R.ProdRealCond。 -/
theorem ProdRealCond.comp {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.ProdRealCond Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ProdRealCond Z fun β i ω => f β i fun α => V α i ω := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
/-- 改写后证明R.ProdRealCond。 -/
theorem zeroGtCongr {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) prodMes) : R.ProdRealCond Z V := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (msA (l i)).aemeasurable
    (msGt2 (l' · i)).aemeasurable).1 (h i), valEqZero39]
/-- 逐点验证R.LocMeasureCond_2。 -/
theorem LocMeasureCond_2.option {V : σ → smVarieties} {v} (h : R.LocMeasureCond_2 V v) {Z z} (hZImpl : R.MesUnif Z z) (hi : R.ProdRealCond Z V) :
    R.LocMeasureCond_2 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (FilterRealCond.add hi (hZImpl.measureGt.add h.2.2)).mono (fun _ => valNonneg27 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [hZImpl.1 (), h.1 α]
  · rintro (_ | α)
    exacts [hZImpl.2.1 (), h.2.1 α]
  have h₁ := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω))
    ((mes4 (z i)).prod (Measure.pi fun α => mes4 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msGt2 (h.1 · i))),
    ArHeights6.prodEqMes] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((addBd17 _ _ _).trans (add_le_add le_rfl (prodLeAdd _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl
/-- 由hg推出所需的g存在。 -/
theorem existsProjectiveVarietiesReal {Z Z' : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : ∃ g : ProjVarsAux, ∀ α, R.RealCond_2 (g • Z α) (Z' α) := by
  choose g hg using fun i => realBd2 (ResGeo.Loc.prodSubms (h · i)) (ResGeo.Loc.prodSubms (h' · i))
  refine ⟨g, fun α => FilterRealCond.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)
/-- 化简后证明所需的W存在。 -/
private theorem measureEq_45 {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCond (w β)) :
    ∃ W : τ → smVarieties, R.LocMeasureCond_2 W w ∧ (∀ i, prodMes.map (fun ω β => W β i ω) = Measure.pi fun β => mes4 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) prodMes := by
  choose W hl hPowEqMatrix hi using fun i => locEqMeasure (ResGeo.Loc.prodSubms (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hPowEqMatrix, hi⟩
  simpa only [hPowEqMatrix, valEqZero39] using zeroGt
/-- 由hW推出所需的W存在。 -/
theorem indepFunGt {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLogCond w) :
    ∃ W : smVarieties, R.MesUnif W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) prodMes := by
  obtain ⟨W, hW, -, hi⟩ := measureEq_45 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.addGtLog (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
/-- 逐点验证所需的W存在。 -/
theorem elimGt_3 {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCond (w β)) :
    ∃ W : τ → smVarieties, R.LocMeasureCond_2 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) prodMes) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.LocMeasureCond_2 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.LocMeasureCond_2 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hPowEqMatrix, hi⟩ := measureEq_45 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => valNonneg27 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have divisorsImageInr := msGt2 (hY.1 · i)
  have ExpBd := msGt2 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) prodMes :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := ciSupLeApplyLe (prodMes.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => mes4 (y γ i)).prod (Measure.pi fun β => mes4 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (divisorsImageInr.prodMk ExpBd), ArHeights6.mesId15,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map divisorsImageInr.aemeasurable ExpBd.aemeasurable).1 hind, hPowEqMatrix] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((prodLeAdd _ _ _ _).trans_eq (by rw [valEqZero39, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl
/-- 由k.1构造subgroupSubgroupEquiv。 -/
private def subgroupSubgroupEquiv (I : Finset MAI) : Subgroup sgEquiv where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)
/-- 用外延性验证所需的K存在。 -/
theorem ProjectiveVarietiesPairwiseCond.projectiveVarietiesEq {ι : Type} {H : ι → Set ProjVarsAux} (h : ProjectiveVarietiesPairwiseCond H) (a : ι) :
    ∃ K : Subgroup ProjVarsAux, (K : Set ProjVarsAux) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => subgroupSubgroupEquiv (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end UFTopUnif
end APF.Ultralimits
end

/- P.M98904 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 由线性关系推出幂的上界。 -/
theorem powLeCard_13 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.subA i).card := by
  filter_upwards [R.hJA.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJA : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ hJA
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : ResGeo.UFRep.iocFilter ⌊R.J i ^ 10⌋₊ ⊆ R.subA i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.subA i).card :=
    (ResGeo.UFRep.powLeFilter hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) hJA]
/-- 由filter_mono推出基数至少为一。 -/
private theorem oneLeCard_5 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.subA i).card :=
  (tendstoFilter.eventually_ge_atTop 1).and (R.powLeCard_13.filter_mono R.hU)
/-- 由线性关系推出基数的上界。 -/
private theorem cardStrictBound_8 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.subA i).card := by
  filter_upwards [R.oneLeCard_5] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]
/-- 由1推出P.Prime。 -/
private theorem primeAux_17 {i P : ℕ} (h : P ∈ R.subA i) : P.Prime := (Finset.mem_filter.1 h).2
/-- 由定义得属于R.algMapGt。 -/
private theorem tendstoIff_5 {A : Set (ℕ × ℕ)} : A ∈ R.algMapGt ↔ Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl
open Classical in
/-- 逐点定义filterAux_10。 -/
private noncomputable def filterAux_10 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.subA i).filter fun P => (i, P) ∉ A
/-- 化简后证明属于R.filterAux_10。 -/
private theorem filterIff_17 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.filterAux_10 A i ↔ P ∈ R.subA i ∧ (i, P) ∉ A := by
  simp [filterAux_10]
/-- 改写后证明R.ncardCard恒等式。 -/
private theorem ncardCardEqFilter (A : Set (ℕ × ℕ)) (i : ℕ) : R.ncardCard A i = ((R.filterAux_10 A i).card : ℝ) / (R.subA i).card := by
  rw [ncardCard, ← Set.ncard_coe_finset (R.filterAux_10 A i)]
  simp only [← R.filterIff_17, Finset.setOfPred_mem]
/-- 由ncardCard推出R.ncardCard非负。 -/
private theorem powNonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.ncardCard A i := by
  unfold ncardCard
  positivity
/-- 化简后证明属于R.algMapGt。 -/
private theorem aMembership_36 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.subA i, (i, P) ∈ A) :
    A ∈ R.algMapGt := by
  refine R.tendstoIff_5.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hmiss : R.filterAux_10 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.filterIff_17.1 hP).2 (hi P (R.filterIff_17.1 hP).1)
  simp [ncardCardEqFilter, hmiss]
/-- 给出R.algMapGt.NeBot的实例。 -/
instance : R.algMapGt.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendstoIff_5.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.cardStrictBound_8.mono fun i hi => ?_)
    have hmiss : R.filterAux_10 ∅ i = R.subA i := Finset.ext fun P => by simp [filterIff_17]
    rw [ncardCardEqFilter, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
/-- 给出R.filterPrimes.NeBot的实例。 -/
instance : R.filterPrimes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.algMapGt :=
    R.aMembership_36 (Eventually.of_forall fun _ _ hP => R.primeAux_17 hP)
  obtain ⟨p, hCoeffMemComap, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hCoeffMemComap⟩
/-- 由hS推出Tendsto。 -/
theorem tendstoFilter_4 : Tendsto Prod.fst R.algMapGt (R.U : Filter ℕ) := fun _ hS =>
  R.aMembership_36 (mem_of_superset hS fun _ hi _ _ => hi)
/-- 由comp推出Tendsto。 -/
theorem tendstoFilterPrimes : Tendsto Prod.fst R.filterPrimes (R.U : Filter ℕ) := R.tendstoFilter_4.comp tendsto_comap
/-- 由aMembership_36推出属于R.subA。 -/
theorem aMembershipEventuallyMem : ∀ᶠ p in R.algMapGt, p.2 ∈ R.subA p.1 := R.aMembership_36 (Eventually.of_forall fun _ _ hP => hP)
/-- 由h1推出P.Prime等条件同时成立。 -/
theorem prLePow {i P : ℕ} (h : P ∈ R.subA i) (hJA : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hupAux : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.primeAux_17 h, Nat.ceil_le.1 h1, hupAux, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hupAux.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this
/-- 改写后证明in的等价刻画。 -/
theorem filterPrimesIffPrime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterPrimes, q p) ↔ ∀ᶠ p in R.algMapGt, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [filterPrimes, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2
/-- 沿滤子验证不属于suppLeLog。 -/
theorem tendstoIffSqueezeZeroNotMem (suppLeLog : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ δ i * (R.subA i).card) :
    ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_ hδ)
  filter_upwards [h, R.cardStrictBound_8] with i hi hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.filterIff_17.1 hP).2
/-- 清分母后证明不属于suppLeLog。 -/
private theorem tendstoConstNhdsDivAtTopNotMem (suppLeLog : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIffSqueezeZeroNotMem suppLeLog (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendstoFilter) ?_
  filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
  have hJA : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
  calc ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.subA i).card := mul_le_mul_of_nonneg_left hIcoInclusion.2 (by positivity)
/-- 用外延性验证所需的ℕ存在。 -/
theorem filterMembership_3 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.algMapGt) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.algMapGt := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, hSmoothHypersurfacesEqIdx⟩ := tendstoBd2 R.U R.hU (fun n i => R.ncardCard (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.tendstoIff_5.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.subA i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [hSmoothHypersurfacesEqIdx] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [ncardCardEqFilter, ncardCardEqFilter]
    congr 3
    ext P
    simp +contextual [filterIff_17]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi
/-- 清分母后证明p.1的上界。 -/
theorem powBoundAux_579 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subA i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.algMapGt, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have valuationCond_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (R.subA i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
    have hJA : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
    refine (PrimesCard2.filterLeMul_3 _ (fun _ => R.primeAux_17) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [hIcoInclusion.1, by norm_num])
  filter_upwards [valuationCond_94, R.aMembershipEventuallyMem] with p hp hIcoInclusion
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hIcoInclusion, hlt⟩)
/-- 由线性关系推出p.2。 -/
theorem logLeSubm2 (u : unifOnA) (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.algMapGt, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have valuationCond_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.oneLeCard_5] with i hi hNeA hIcoInclusion
    refine (PrimesCard2.prBd hNeA hi).trans ?_
    have hJA : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hIcoInclusion.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) hJA (zero_le_one.trans hIcoInclusion.1) (abs_nonneg C)])
  filter_upwards [valuationCond_94, R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually h0] with p hp hIcoInclusion hNeA hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.primeAux_17 hIcoInclusion, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hNeA⟩)
/-- 沿滤子验证p.1的上界。 -/
theorem powBoundAux_58 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.filterPrimes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subA i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i hi0Aux hi
    refine le_trans (le_of_eq ?_) (hi ((R.subA i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.primeAux_17]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (hi0Aux P)]
  refine R.filterPrimesIffPrime.2 ((R.powBoundAux_579 g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _
/-- 由2推出p.2。 -/
theorem filterPrimes_2 (u : unifOnA) (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filterPrimesIffPrime.2 ((R.logLeSubm2 u hu h0).mono fun _ hp _ => hp)
/-- 由线性关系推出幂的上界。 -/
private theorem powLeCard_10 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algMapGt) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.tendstoIff_5.1 hS).eventually_le_const one_half_pos, R.cardStrictBound_8, R.oneLeCard_5]
    with i hi hpos hIcoInclusion
  rw [ncardCardEqFilter, div_le_iff₀ hpos] at hi
  set T := R.filterAux_10 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.subA i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.filterIff_17.2 ⟨hP, hn⟩)
  have hcard : ((R.subA i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hIcoInclusion.2]
/-- 整理多项式得Tendsto。 -/
private theorem tendstoGtLog_24 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diffExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendstoFilter
  refine Tendsto.congr' ?_ (by simpa using hconst.add (diffExp.const_mul 10))
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring
/-- 借助单调性证明乘积的上界。 -/
private theorem addLePow_98 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1, tendstoFilter.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num
/-- 分情形证明所需的Ps存在。 -/
theorem pairwiseGtDisjoint_2 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.subA i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt)
    (N : ℕ → ℕ) (hN : R.FilterExp2 (coeffEqSupp N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algMapGt := by
    filter_upwards [hm, R.logLeSubm2 (coeffEqSupp N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have honeA : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hIcoInclusion : ∀ P ∈ S i, P ∈ R.subA i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have diffExp : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.primeAux_17 (hIcoInclusion P hP)).pos) (R.prLePow (hIcoInclusion P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, hENNRealGt⟩ := PrimesCard2.pairwiseLeLog (S i) (fun P hP => R.primeAux_17 (hIcoInclusion P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL diffExp m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => hENNRealGt⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj hENNRealGt using honeA
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have htRank : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.oneLeCard_5, R.addLePow_98 m w, R.powLeCard_10 S hS] with i hJA hAddLeFoldl hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le hJA.1
    obtain ⟨h1, h2⟩ := hENNRealGt i hJA.1 (hAddLeFoldl.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendstoGtLog_24.const_sub w)
    tendsto_const_nhds (htRank.mono fun _ h => h.1) (htRank.mono fun _ h => h.2)
end UFTopUnif
end APF.Ultralimits
end

/- P.M74467 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits
section CharZeroIntermediateFieldCond
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
end CharZeroIntermediateFieldCond
section Box
/-- 由2推出指数非负。 -/
private theorem expNonneg6 (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le
/-- 由线性关系推出指数的上界。 -/
private theorem expLeIcc (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := expNonneg6 z
  have h1 := Int.lt_floor_add_one (Real.exp z)
  have h2 : (((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℤ) : ℝ) = ((2 * ⌊Real.exp z⌋ + 1 : ℤ) : ℝ) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc_of_le _ _ (by omega)]
    congr 1
    ring
  have h3 : (0 : ℝ) ≤ ⌊Real.exp z⌋ := by exact_mod_cast h0
  push_cast at h2
  linarith
/-- 由整数约束推出S.ncard的上界。 -/
private theorem ncardLe {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2 : ((Set.Ico a (a + d)).ncard : ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have : (S.ncard : ℤ) ≤ d := by omega
  exact_mod_cast this
/-- 借助单调性证明fderivEqAdd的上界。 -/
private theorem mesLeExp10 {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    fderivEqAdd (mes4 z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have h0 := expNonneg6 z
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (unifLeNcard (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact expLeIcc z
/-- 由isProbMeasMeas推出IsProbabilityMeasure。 -/
theorem isProbabilityMeasureMeasure_2 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (mesAux10 z u) := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  infer_instance
/-- 用外延性验证所需的ρ存在。 -/
private theorem isProbMeasEqMeas (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : ∃ ρ : Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x / (u : ℤ), x % (u : ℤ))) = mesAux10 z u ∧ fderivEqAdd (mes4 z) ρ ≤ 2 * u / Real.exp z := by
  have h0 := expNonneg6 z
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hM : ⌊Real.exp (z - Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with hMdefA
  have hq : 0 ≤ M / u := Int.ediv_nonneg h0 hu'.le
  have hdivAux := Int.mul_ediv_add_emod M u
  have hr0 := Int.emod_nonneg M hu'.ne'
  have hr1 := Int.emod_lt_of_pos M hu'
  have hNeA : (Set.Ico (-(u * (M / u))) (u * (M / u) + u) : Set ℤ).Nonempty :=
    ⟨0, by constructor <;> nlinarith [mul_nonneg hu'.le hq]⟩
  refine ⟨uniformOn (Set.Ico (-(u * (M / u))) (u * (M / u) + u)),
    isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) hNeA, ?_, ?_⟩
  · have hinj : Function.Injective fun x : ℤ => (x / (u : ℤ), x % (u : ℤ)) := fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, h1, h2]
    rw [unifOn2 (Set.finite_Ico _ _) hinj, mesAux10, mes4, hM,
      unifOn3 (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      · rw [Int.le_ediv_iff_mul_le hu']
        linarith
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hu']
        linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨b + u * a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
  · rw [← Int.cast_natCast u]
    refine mesLeExp10 (Set.finite_Ico _ _) hNeA ?_ ?_
    · refine ncardLe (a := -M) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
    · refine ncardLe (a := M + 1) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdefA] at hx ⊢
      omega
/-- 逐点验证乘积的上界。 -/
theorem measureLeExp_3 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    fderivEqAdd ((mesAux10 z u).map fun c => (u : ℤ) * c.1 + c.2) (mes4 z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := isProbMeasEqMeas z hu
  rw [← h₁, Measure.map_map Measurable.of_discrete Measurable.of_discrete, absMesEq]
  have : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id :=
    funext fun x => Int.mul_ediv_add_emod x u
  rwa [this, Measure.map_id]
/-- 由isProbMeasMeas推出对数的上界。 -/
theorem measureLeExp_6 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    fderivEqAdd ((mes4 z).map fun x => x / (u : ℤ)) (mes4 (z - Real.log u)) ≤ 2 * u / Real.exp z := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  have h := (ciSupLeApplyLe _ _ Prod.fst).trans (mesLeExp4 z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod, measure_univ,
    one_smul] at h
end Box
end APF.Ultralimits
end

/- P.M19073 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
/-- 改写后证明两项恒等式。 -/
theorem fEq_5 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 化简后证明R.FilterRealCond。 -/
theorem mulOneDivIsBigOReflGt (C : ℝ) : R.FilterRealCond fun i => C / R.J i := by
  simpa only [mul_one_div, FilterRealCond] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
/-- 验证R.J为正。 -/
theorem valuePos_18 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendstoFilter.eventually_gt_atTop 0
/-- 由线性关系推出R.FilterRealCond。 -/
theorem expGt_6 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.FilterRealCond fun i => 2 * u i / Real.exp (z i) := by
  refine fEq_5 (mulOneDivIsBigOReflGt 2) (fun i => by positivity) ?_
  filter_upwards [hu, valuePos_18] with i h hJA
  rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
  linarith
/-- 化简后证明R.MesUnif的等价刻画。 -/
theorem locIff_2P1483 {Z : smVarieties} {z} : R.MesUnif Z z ↔
    (∀ i, Loc (Z i)) ∧ R.FilterLogCond z ∧ R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [mes26 (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [mes26 (l _)] using h⟩
/-- 要求R.FilterRealCond。 -/
def MesProd (R : UFTopUnif) (Z : smVarieties) (z : ℕ → ℝ) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((mes4 (z i)).prod (prodMes.map fun ω β => V β i ω))
/-- 化简后证明MesProd。 -/
theorem fEqLocIff {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (hi : R.ProdRealCond Z V) : MesProd R Z z V := by
  refine fEq_5 (hi.add (locIff_2P1483.1 h).2.2) (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
  refine (addBd17 _ ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using prodLeAdd (prodMes.map (Z i)) (mes4 (z i)) (prodMes.map fun ω β => V β i ω) (prodMes.map fun ω β => V β i ω)
/-- 改写后证明R.MesUnif等条件同时成立。 -/
theorem MesProd.measureFEq {Z : smVarieties} {z} {V : τ → smVarieties} (h : MesProd R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.FilterLogCond z) : R.MesUnif Z z ∧ R.ProdRealCond Z V := by
  have h₁ : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
    refine fEq_5 h (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
    have := discreteSpaceLe ((l i).evalEqZero (ResGeo.Loc.prodSubms fun β => l' β i)) Prod.fst
      ((mes4 (z i)).prod (prodMes.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨locIff_2P1483.2 ⟨l, hz, h₁⟩,
    fEq_5 (IsBigO.add h h₁) (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (addBd17 _ ((mes4 (z i)).prod (prodMes.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [absMesEq (prodMes.map (Z i))]
  simpa using prodLeAdd (mes4 (z i)) (prodMes.map (Z i)) (prodMes.map fun ω β => V β i ω) (prodMes.map fun ω β => V β i ω)
section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]
/-- 借助单调性证明和式的上界。 -/
theorem measureBound_3 {Z : MSS → ℤ} {V : MSS → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    fderivEqAdd (prodMes.map fun ω => (Z ω + f (V ω), V ω)) ((mes4 z).prod (prodMes.map V)) ≤
      fderivEqAdd (prodMes.map fun ω => (Z ω, V ω)) ((mes4 z).prod (prodMes.map V)) +
        (2 * |N| / Real.exp z + prodMes.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (addBd17 _ _ _).trans (add_le_add
    (discreteSpaceLe (l.evalEqZero l') (fun c => (c.1 + f c.2, c.2)) ((mes4 z).prod (prodMes.map V))) ?_)
  refine (prodLeReal (mes4 z) (mes4 z) (prodMes.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v hvAux => ?_).trans ?_
  · refine (mesLeExp2 z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 hvAux).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (msA l') MeasurableSet.of_discrete]
    rfl
/-- 改写后证明fderivEqAdd的上界。 -/
theorem prodBound_5 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : MSS → α} {V : MSS → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    fderivEqAdd (prodMes.map fun ω => (f (Z ω), V ω)) (p'.prod (prodMes.map V)) ≤
      fderivEqAdd (prodMes.map fun ω => (Z ω, V ω)) (p.prod (prodMes.map V)) + fderivEqAdd (p.map f) p' := by
  refine (addBd17 _ _ _).trans (add_le_add (discreteSpaceLe (l.evalEqZero l') (Prod.map f id) (p.prod (prodMes.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' (prodMes.map V) (prodMes.map V)
/-- 改写后证明商的上界。 -/
theorem prodLeMeasure {W X : MSS → ℤ} {V : MSS → β} (liftAux : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) prodMes) :
    fderivEqAdd (prodMes.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((mesAux10 x Q).prod (prodMes.map V)) ≤
      (fderivEqAdd (prodMes.map W) (mes4 x) + 2 * Q / Real.exp x) +
        (fderivEqAdd (prodMes.map fun ω => (X ω, V ω)) ((mes4 x).prod (prodMes.map V)) + 2 * Q / Real.exp x) := by
  have := isProbMeasMeas (u := Q) (by exact_mod_cast hQ)
  have hLocEqLift : Loc fun ω => W ω / (Q : ℤ) := liftAux.comp (· / (Q : ℤ))
  have hLocEq_30 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).evalEqZero l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) prodMes :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := discreteSpaceLe (hLocEqLift.evalEqZero hLocEq_30) MeasurableEquiv.prodAssoc.symm
    ((mes4 (x - Real.log Q)).prod ((mesAux6 Q).prod (prodMes.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show prodMes.map (ResGeo.pairV _ _) = _ from hi'.map_prod_eq_prod_map_map (msA hLocEqLift).aemeasurable
    (msA hLocEq_30).aemeasurable]
  refine (prodLeAdd _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (addBd17 _ _ _).trans (add_le_add (discreteSpaceLe liftAux (· / (Q : ℤ)) _) (measureLeExp_6 x hQ))
  · exact (prodBound_5 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (mesLeExp x hQ))
end Index
/-- 逐点验证R.LocMeasureCond_2。 -/
theorem optionFinCases_2 {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y) (h : R.ProdRealCond X fun _ : Unit => Y) :
    R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
end APF.Ultralimits.IdxDiscrete
end

/- P.M43777 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
section Index
variable {σ : Type} [Fintype σ]
/-- 验证eventProb非负。 -/
theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
variable [DecidableEq σ] {q : ℕ} [NeZero q]
/-- 用反证法证明fderivEqAdd的上界。 -/
theorem measureNeZMod {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → MSS → ZMod q} (h : LocU fun ω α => E α ω) :
    fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q) ≤
      eventProb fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← mes16 h]
  refine (realBd3 ((ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hNeA => hcon ⟨α, hNeA⟩
  simp only [Function.comp, this, ZMod.val_intCast]
end Index
section Hom
variable {σ τ K : Type} [CommRing K]
end Hom
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 沿滤子验证p.2.Prime。 -/
theorem primeAux_13 : ∀ᶠ p in R.algMapGt, p.2.Prime := by
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 1)] with p h hJA
  exact (R.prLePow h hJA).1
/-- 沿滤子验证R.algMapGt恒等式。 -/
theorem primesIff_2 {f g : ℕ × ℕ → ℝ} :
    f =O[R.algMapGt] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterPrimes] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.filterPrimesIffPrime]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, primeAux_13] with p hp hP using hp hP
/-- 化简后证明幂的等价刻画。 -/
theorem primesIff {Z : σ → smVarieties} : R.MeasureUniformOnCond_2 Z ↔
    (fun p : ℕ × Nat.Primes => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => mesAux6 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterPrimes] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact primesIff_2
/-- 由线性关系推出幂的上界。 -/
theorem powLeExp_9 : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) := by
  rw [R.filterPrimesIffPrime]
  have diffExp := (Real.tendsto_log_atTop.comp (tendstoFilter (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 2), R.tendstoFilter_4.eventually diffExp]
    with p h hJA hl _
  have hP := (R.prLePow h (by linarith)).2.2.1
  have hJ0Aux : 0 < R.J p.1 := by linarith
  have h11Core : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hAlgNeZero : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hJ0Aux]
        ring
    _ ≤ Real.exp (R.logA17 p.1) := by
        rw [logA17, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hAlgNeZero)
/-- 沿滤子验证乘积的上界。 -/
theorem mulLeExp_5 {z : ℕ → ℝ} (hz : R.FilterLogCond z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.FilterExp2 (coeffEqSupp Q))
    (h : R.logLeRk2 (fun i => Real.log (Q i)) < R.logLeRk2 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have diffExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have h₁ := diffExp.add hQ.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendstoGtTop5 h, valuePos_18] with i hi hJA
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJA, ← Real.log_mul hJA.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJA hAevalGtElim)).1 hi).le
/-- 沿滤子验证IsUnit。 -/
theorem filterPrimesIsUnit {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.filterPrimes_2 u hu h0] with p hp
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left
/-- 用反证法证明R.FilterPrimesPrimes。 -/
theorem fEqValueNonnegGt [DecidableEq σ] [DecidableEq τ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) {Z' : τ → smVarieties}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterPrimes, Function.Surjective (Φ p))
    (hZImpl : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.FilterPrimesPrimes Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, fEq_5 h.2 (fun _ => valNonneg6 _) (Eventually.of_forall fun p => mesSmLe fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (ResGeo.cardEqSubtype _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (hZImpl p ω)) β)
end APF.Ultralimits.IdxDiscrete
end

/- P.M61676 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 清分母后证明R.MesUnif等条件同时成立。 -/
theorem addGt_9 {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i)) (hi : R.ProdRealCond Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BelowA (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.MesUnif (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ProdRealCond (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨locAux_68, hz, -⟩ := locIff_2P1483.1 h
  have locFinrankCondition := fun i => ResGeo.Loc.prodSubms fun β => l β i
  refine MesProd.measureFEq ?_ (fun i => ((locAux_68 i).evalEqZero (locFinrankCondition i)).comp fun c => c.1 + f i c.2) l hz
  refine fEq_5 (IsBigO.add (fEqLocIff h hi) (IsBigO.add (mulOneDivIsBigOReflGt (2 * |C|)) hb)) (fun _ => valNonneg27 _ _) ?_
  filter_upwards [valuePos_18] with i hJA
  refine (measureBound_3 (locAux_68 i) (locFinrankCondition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJA, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
/-- 分情形证明R.LocMeasureCond_2等条件同时成立。 -/
theorem updateGt_3 [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.BelowA (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.LocMeasureCond_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.SameLaw Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := addGt_9 (h.addGtLog α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.measureGtMono α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.LocMeasureCond_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.monoNonneg h₃⟩
/-- 沿滤子验证R.MesUnif等条件同时成立。 -/
theorem measureFEqFEq {Z₁ Z₀ : smVarieties} {z} {V : τ → smVarieties} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.FilterLogCond z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((mes4 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (prodMes.map fun ω β => V β i ω))) :
    R.MesUnif (coeffEqSupp u • Z₁ + Z₀) z ∧ R.ProdRealCond (coeffEqSupp u • Z₁ + Z₀) V := by
  refine MesProd.measureFEq ?_ (fun i => ((l₁ i).evalEqZero (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine fEq_5 (IsBigO.add h (expGt_6 (hu.mono fun _ h => h.2))) (fun _ => valNonneg27 _ _) ?_
  filter_upwards [hu] with i hu
  have := isProbabilityMeasureMeasure_2 (z i) hu.1
  exact (prodBound_5 ((l₁ i).evalEqZero (l₀ i)) (ResGeo.Loc.prodSubms fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (measureLeExp_3 _ hu.1))
/-- 改写后证明R.subfieldAux_2。 -/
theorem LocMeasureCond_2.detNeMap {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) : R.subfieldAux_2 Z fun α => R.logLeRk2 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.FilterRealCond fun i => fderivEqAdd ((mes4 (z α i)).map fun x => x % (Q α i : ℤ)) (mesAux6 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, mes14, valEqZero39]
      exact isBigO_zero _ _
    · exact fEq_5 (expGt_6 (mulLeExp_5 (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => valNonneg27 _ _)
        (Eventually.of_forall fun i => mesLeExp _ (h1 α i))
  refine fEq_5 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => valNonneg27 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (mesBd2 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((measBd _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
/-- 分情形证明R.subfieldAux_2。 -/
theorem subfieldAux_2.comp {Z : σ → smVarieties} {t} (h : R.subfieldAux_2 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.subfieldAux_2 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hinAux : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hcaseA : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h1Core : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h1Core (fun α => ?_) fun α => ?_
  · refine fEq_5 h' (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbMeasMeas (u := Q' α i) (by exact_mod_cast h1Core α i)
    have hle := discreteSpaceLe ((ResGeo.Loc.prodSubms fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => mesAux6 (Q' α i))
    rw [mes11] at hle
    simpa only [Function.comp_def, hinAux] using hle
  · rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact hE β
    · rw [hα]
      exact cGt 1
  · rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact hQ β
    · exact Or.inl hα
/-- 化简后证明所需的X₃存在。 -/
theorem existsRealZMODCond {X Y X₂ Y₂ : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (h₂ : R.LocMeasureCond_2 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.RealZMODCond Q X X₂) :
    ∃ X₃, R.LocMeasureCond_2 ![X₃, Y] ![x, y] ∧ R.LocMeasureCond_2 ![X₃, Y₂] ![x, y] ∧ R.RealZMODCond Q X X₃ ∧ R.RealZMODCond Q X₃ X₂ := by
  have natural3 : ∀ i, Loc (X i) := h.1 0
  have natural2 : ∀ i, Loc (Y i) := h.1 1
  have hLocEq_29 : ∀ i, Loc (X₂ i) := h₂.1 0
  have hLocEq_62 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.FilterLogCond x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := indepFunGt l hx
  have liftAux := (locIff_2P1483.1 hW).1
  have key : ∀ {A B : smVarieties}, R.LocMeasureCond_2 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) prodMes) →
      R.LocMeasureCond_2 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : MesProd R A x fun _ : Unit => B := fEqLocIff (hAB.addGtLog 0) (hAB.measureGtMono 0 (fun _ => 1) (by simp))
    have hn := expGt_6 (hQ.mono fun _ h => h.2)
    have h₃ := measureFEqFEq (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (liftAux i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (fEq_5 (((locIff_2P1483.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => valNonneg27 _ _)
        (hQ.mono fun i hQ => prodLeMeasure (liftAux i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact optionFinCases_2 h₃.1 (hAB.addGtLog 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have hmodAux : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, hLocEq_62]
  refine ⟨_, c₁, c₂.monoValueNonneg_2 l₃ (monoValueNonneg_3 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine fEq_5 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact RealCond_2.reflA _
  · simp only [RealZMODCond, hmodAux, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact fEq_5 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((hmodAux i ω).symm.trans hc))
section SubmCond_2
variable [DecidableEq σ] [DecidableEq τ]
/-- 由hE推出所需的E存在。 -/
theorem zModLePow {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (h : R.MeasureUniformOnCond_2 Z) : ∃ E, R.FilterPrimesPrimes Z E := by
  choose E hE hEImpl using fun p : ℕ × Nat.Primes =>
    zLeMes (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    fEq_5 (primesIff.1 h) (fun _ => valNonneg6 _) (Eventually.of_forall hEImpl)⟩
/-- 由primesIff.2推出该结论。 -/
theorem FilterPrimesPrimes.primesIffFEq {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) : R.MeasureUniformOnCond_2 Z :=
  primesIff.2 (fEq_5 h.2 (fun _ => valNonneg27 _ _) (h.1.mono fun p hp => measureNeZMod (fun α => l α p.1) hp))
/-- 由定义得R.FilterPrimesPrimes。 -/
theorem FilterPrimesPrimes.comp {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (e : τ ↪ σ) : R.FilterPrimesPrimes (Z ∘ e) fun p => E p ∘ e :=
  fEqValueNonnegGt h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
/-- 由h.1.mono推出R.FilterPrimesPrimes。 -/
theorem FilterPrimesPrimes.smul {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) :
    R.FilterPrimesPrimes (fun α => g • Z α) fun p α => moveVar (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.locA (g p.1), fEq_5 h.2 (fun _ => valNonneg6 _) (h.1.mono fun p hp => ?_)⟩
  exact (ResGeo.locE2 (g p.1) ((hp.1.evalEqZero (ResGeo.Loc.prodSubms fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
/-- 分情形证明R.FilterPrimesPrimes。 -/
theorem FilterPrimesPrimes.fEqIsBigO {Z Z' : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : R.FilterPrimesPrimes Z' E := by
  refine ⟨h.1, fEq_5 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendstoFilterPrimes))
    (fun _ => valNonneg6 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hZImpl : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hZImpl]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hZImpl⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
/-- 分情形证明R.FilterPrimesPrimes。 -/
theorem FilterPrimesPrimes.mvPDvdEval {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.FilterPrimesPrimes (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := fEqValueNonnegGt h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => poly8 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((filterPrimesIsUnit hβ h0).mono fun p hp => surjPoly hNeA hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [poly8, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
end SubmCond_2
/-- 由线性关系推出该结论。 -/
theorem LocMeasureCond_2.cardCompTendsto {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) : R.MeasureUniformOnCond_2 Z := by
  have hn := (h.2.2.add (mulOneDivIsBigOReflGt (Fintype.card σ * 2))).comp_tendsto R.tendstoFilterPrimes
  refine primesIff.2 (fEq_5 hn (fun _ => valNonneg27 _ _) ?_)
  filter_upwards [powLeExp_9, R.tendstoFilterPrimes.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendstoFilterPrimes.eventually valuePos_18] with p hp hz hJA
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (mesBd2 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((measBd _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (mesLeExp _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
  linarith [Real.exp_le_exp.2 (hz α)]
/-- 由hE推出该结论。 -/
theorem MeasureUniformOnCond_2.comp {Z : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.MeasureUniformOnCond_2 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := zModLePow l h
  exact (hE.comp e).primesIffFEq fun β => l (e β)
/-- 由primesIff.2推出Z'。 -/
theorem MeasureUniformOnCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.MeasureUniformOnCond_2 Z' := by
  refine primesIff.2 (fEq_5 ((IsBigO.comp_tendsto hl.symm R.tendstoFilterPrimes).add (primesIff.1 h))
    (fun _ => valNonneg27 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := mesBd2 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (prodMes.map fun ω α => Z α p.1 ω)
  rwa [mesMapGt (ResGeo.Loc.prodSubms fun α => l α p.1)] at this
/-- 分情形证明Function.update。 -/
theorem MeasureUniformOnCond_2.mvPDvdEval [DecidableEq σ] {Z : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.MeasureUniformOnCond_2 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := zModLePow l h
  refine (hE.mvPDvdEval hNeA hβ h0).primesIffFEq fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).evalEqZero (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end UFTopUnif
end APF.Ultralimits
end

/- P.M91480 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
section CharZeroIntermediateFieldCond
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
/-- 改写后证明fderivEqAdd的上界。 -/
theorem addBound_339 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : fderivEqAdd (p.map f) q ≤ ε) (h' : fderivEqAdd (q.map g) r ≤ ε') : fderivEqAdd (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := ciSupLeApplyLe (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (addBd17 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')
/-- 用外延性验证uniformOn恒等式。 -/
theorem uniformOnEq {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, unifEqNcard hA,
    unifEqNcard (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]
variable [Countable α] [Countable β] [Countable γ]
omit [Countable γ] in
/-- 改写后证明fderivEqAdd的上界。 -/
theorem prodBound_20 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ fderivEqAdd (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' q q
/-- 改写后证明fderivEqAdd的上界。 -/
theorem prodBound_23 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ fderivEqAdd (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using prodLeAdd p p (q.map f) q'
/-- 用外延性验证p.prod恒等式。 -/
theorem prodEq_83 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end CharZeroIntermediateFieldCond
/-- 改写后证明乘积恒等式。 -/
theorem measureEq_44 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (mesAux6 Q).map (fun r => (a * r + m) % Q) = mesAux6 Q := by
  have hAevalGtElim : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ hAevalGtElim.ne', Int.emod_lt_of_pos _ hAevalGtElim⟩
  rw [mesAux6, uniformOnEq (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]
/-- 逐点验证差的上界。 -/
theorem measureBound_4 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    fderivEqAdd (p.map fun x => (m - x) % Q) (mesAux6 Q) ≤ fderivEqAdd (p.map fun x => x % Q) (mesAux6 Q) := by
  have := isProbMeasMeas hQ
  have h := addBound_339 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (fderivEqAdd · _) (measureEq_44 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (valEqZero39 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]
/-- 改写后证明差的上界。 -/
theorem prodLeMeasure_2 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    fderivEqAdd ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((mesAux6 Q).prod (mesAux6 Q')) ≤
      fderivEqAdd (p.map fun x => x % Q) (mesAux6 Q) + fderivEqAdd (q.map fun x => x % Q') (mesAux6 Q') := by
  have := isProbMeasMeas hQ
  have := isProbMeasMeas hQ'
  have h₀ : fderivEqAdd ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, valEqZero39]
  have h₁ := prodLeReal q (mesAux6 Q') p (fun v x => (g v - x) % Q') ∅ (valNonneg27 _ _)
    fun v _ => measureBound_4 q hQ' (g v)
  have h₂ : fderivEqAdd (((mesAux6 Q').prod p).map Prod.swap) (p.prod (mesAux6 Q')) ≤ 0 := by rw [Measure.prod_swap, valEqZero39]
  have h := addBound_339 (addBound_339 (addBound_339 h₀ h₁) h₂) (prodBound_20 p (mesAux6 Q) (mesAux6 Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h
/-- 由线性关系推出乘积的上界。 -/
private theorem expHc {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hvAux : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith
/-- 逐点验证对数的上界。 -/
theorem measureLeExp_9 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((mes4 (x + Real.log c)).prod (mes4 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbMeasMeas hc1
  have h₁ := prodLeReal (mes4 x) (mes4 x) (mes4 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v hvAux =>
      (mesLeExp2 x _).trans (by gcongr; exact expHc hc (not_lt.1 hvAux))
  rw [measureReal_def, ArHeights6.mesEqZero2, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (prodBound_23 (mes4 x) (mes4 y) (mesAux10 y c) _).trans (mesLeExp4 y hc)
  have h₃ : fderivEqAdd (((mes4 x).prod (mesAux10 y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((mes4 x).prod (mesAux10 y c)) ≤ 0 := by
    refine (prodBound_23 _ _ _ _).trans ((prodBound_23 _ _ _ _).trans ?_)
    rw [measureEq_44 hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), valEqZero39]
  have h₄ : fderivEqAdd (((mes4 x).prod (mesAux10 y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((mesAux10 (x + Real.log c) c).prod (mes4 (y - Real.log c))) ≤ 0 := by
    rw [prodEq_83, mesAux10, add_sub_cancel_right, valEqZero39]
  have h₅ := (prodBound_20 _ _ (mes4 (y - Real.log c)) _).trans (measureLeExp_3 (x + Real.log c) hc)
  have h := addBound_339 (addBound_339 (addBound_339 (addBound_339 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith
/-- 改写后证明对数的上界。 -/
theorem measureLeExp_7 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (mes4 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : fderivEqAdd (((mes4 (x + Real.log c)).prod (mes4 (y - Real.log c))).map Prod.fst)
      (mes4 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, valEqZero39]
  simpa only [add_zero] using addBound_339 (measureLeExp_9 x y hc hac) h₁
/-- 逐点验证乘积的上界。 -/
theorem measureLeExp_5 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((mesAux6 Q).prod (mesAux6 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (fderivEqAdd ((mes4 (x + Real.log u)).map fun t => t % Q) (mesAux6 Q) +
          fderivEqAdd ((mes4 (y - Real.log u)).map fun t => t % Q') (mesAux6 Q')) := by
  have := isProbMeasMeas hQ
  have := isProbMeasMeas hQ'
  have h := addBound_339 (measureLeExp_9 x y hu (Nat.coprime_one_left u)) (prodLeMeasure_2 _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]
section MaxCandidateOrderCond
variable {κ τ : Type} [Fintype κ] [Fintype τ]
/-- 逐点定义liE。 -/
def liE (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)
/-- 用外延性验证Measure.pi恒等式。 -/
theorem measureEq_34 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      liE = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : liE ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [liE, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]
/-- 改写后证明fderivEqAdd的上界。 -/
theorem measureLeInl (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    fderivEqAdd ((Measure.pi μ).map fun v =>
             liE (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, fderivEqAdd (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, fderivEqAdd ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := ciSupLeApplyLe
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) liE
  rw [measureEq_34, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← measureEq_34 μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (prodLeAdd _ _ _ _).trans (add_le_add (mesLeSum _ _) (mesLeSum _ _))
end MaxCandidateOrderCond
end APF.Ultralimits.OfDiscreteIco
end

/- P.M36104 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.AbsLtOneIffHouseSumLeSumHouse
/-- 由多项式不等式推出指数的上界。 -/
private theorem indicatorEqBound_2 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ indicator2 F ∧ 1 ≤ logAux_4 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) ∧ (1 : ℝ) ≤
          ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ ∧
      2 * (⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ : ℝ) ≤ Real.exp (3 * logAux_4 F) := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcongAux_3 : (indicator2 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [indicator2]
  have logAux_162 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hl2Aux : (2 : ℝ) ≤ indicator2 F := by rw [hcongAux_3]; linarith
                                             [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have realAux_36 : (indicator2 F : ℝ) ≤ 3 * finrank ℚ F := by rw [hcongAux_3]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hByEq_16 : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExp F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := rfl
  have hOneEq_13 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hByEq_16
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hExpEq_17 : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscriminant F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExp F ≤ Real.exp (logAux_4 F) := by
    rw [hExpEq_17]; nlinarith
  have hX1 : 1 ≤ logAux_4 F := by
    unfold logAux_4
    have h6Aux : 1 ≤ Real.log (3 * finrankExp F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have cardAux_132 : (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) := by nlinarith
  set x : ℝ := 8 * indicator2 F * finrank ℚ F * finrankExp F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hl2Aux, hX1, cardAux_132, by linarith, hg1, ?_⟩
  have toIntegerAux : (3 * finrankExp F) ^ 3 ≤ Real.exp (3 * logAux_4 F) := by
    rw [show 3 * logAux_4 F = (3 : ℕ) * logAux_4 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExp F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExp F := by linarith
    have h1 : (indicator2 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hFinrankExpEq : x ≤ 12 * finrankExp F ^ 2 := by nlinarith
  nlinarith
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_404 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hd0Aux : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLdNonneg : Real.log d ≤ X := (Real.log_le_iff_le_exp hd0Aux).2 hd
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hpowA : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hd0Aux.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hSumNeZero : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith
/-- 由线性关系推出幂的上界。 -/
private theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_93 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hClosedBallMembership : 0 < X := by linarith
  have hltAux : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have logAux_160 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hCoeffEqConstantCoeff : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hClosedBallMembership.le]
  have toConeAux : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hMapSubLeEq : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hd0Aux : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hd2Core : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hd0Aux hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have isUnitAux_123 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast powLeExp_4 (l + 1)
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := powLeExp_4 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hd2Core isUnitAux_123 (by positivity) (Real.exp_pos _).le) h8Aux (by norm_num)
      (by positivity)
  have housePhase : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExp_2 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [housePhase]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExp_2 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := powLeExp_4 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h8Aux hd2Core (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpEq_32 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpEq_32]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hprodA : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogLeLx : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogLeLx (by positivity)
          (by positivity)
      have honeA : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          isUnitAux_123.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h8Aux hd hd0Aux (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
/-- 由多项式不等式推出和式的上界。 -/
private theorem addLeExp_5 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith
/-- 由多项式不等式推出指数的上界。 -/
private theorem expAux_102 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hd1Core : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLdef
  have hL : (2 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hL0Aux : (0 : ℝ) ≤ L := by linarith
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have logAux_160 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hL0Aux hClosedBallMembership) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hCoeffEqConstantCoeff : X ≤ Q / 4 := by
    have := mul_nonneg hClosedBallMembership (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have toConeAux : L ≤ L * X := by nlinarith
  have hMapSubLeEq : 4 ≤ Q := by rw [hQ]; nlinarith
  have he2Core : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have housePhase : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := powLeExp_4
  have hd2Core : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h8Aux : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine addLeExp_5 ?_ (by positivity)
    rw [housePhase]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hLtOfLeOfNeEq : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hl1Aux : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEq_53 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hinAux : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hvAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [housePhase]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have cardBaseChange : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQ2Aux : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpEq_26 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQ2Aux, hExpEq_26, hExpEq_53]
  have coefficientNormAux : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have hT2Core : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  have coefficientNormMvPoly : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := cardBaseChange
  linarith
/-- 由多项式不等式推出该结论。 -/
theorem indicatorEqFinrank : ArithAllDegreesFormCond_26 := by
  intro castAddEmbAux primeCond_23 hCD onePtD frobLim hKC F _ _
  classical
  obtain ⟨hl2Aux, hX1, cardAux_132, hSmulNeZeroDistinct, hg1, hg3⟩ := indicatorEqBound_2 F
  set l := indicator2 F with hl
  set X := logAux_4 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * indicator2 F * finrank ℚ F * finrankExp F⌉₊ with hg
  obtain ⟨sc, c, hscAux, hfr, hwt⟩ := castAddEmbAux F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hG1Core : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hG0Aux : 0 < G := by linarith
  obtain ⟨tendstoAux_16, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set expAux_163 : ℝ := Real.exp (-(Λ / 2)) with hValuePos_40
  set hFinSuccEquivCEq : ℝ := Real.exp (-(Λ / 4)) with polynomialAux_120
  set hIntegralBoundEq : ℝ := hFinSuccEquivCEq / (5 * d * D + 1) with hAddBound_32
  have hD0 : 0 < D := by positivity
  have hLogEqBy_35 : 2 ≤ l := by exact_mod_cast hl2Aux
  have hd1Core : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hLogBound_121, hActEq_2⟩ := logBound_404 l X d g hLogEqBy_35 hX1 hd1Core cardAux_132 hg1 hg3
  obtain ⟨hExpBound_25, finsuppSingle_53, realAux_47, finrankAux_24, keyAux_7⟩ := expBound_93 l X d hLogEqBy_35 hX1 hd1Core cardAux_132
  have hAddLePow := expAux_102 l X d g hLogEqBy_35 hX1 hd1Core cardAux_132 hg1 hg3
  obtain ⟨s', hLogHeightEqBy_6, hs'⟩ := primeCond_23 F (fun i => valueAux sc (c i)) G D hFinSuccEquivCEq hG1Core ⟨tendstoAux_16, b', hb, hb'⟩ hLogBound_121
    (Real.exp_pos _) hExpBound_25
  let S : Set F := {h | TraceHouseCond (fun i => valueAux sc (c i)) h ∧
    HouseFinrankCond (fun i => valueAux sc (c i)) ((s' : F) * h) hIntegralBoundEq}
  have hCastAddEmb : 0 < hIntegralBoundEq := by positivity
  obtain ⟨a, ha0, integerAux_19, haS⟩ := hCD F S D hFinSuccEquivCEq
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := sumMemCard (s' : F) hIntegralBoundEq t fun x hx => ht hx
    refine hs' _ h1 (arithAllDegreesForm_37 h2 ?_)
    rw [hAddBound_32, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseEqExpLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := integerAux_19.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aevalMemSubm_2, htf, hCastAddEmb_2⟩ := onePtD F a A ha0 hHouseEqExpLeExp
  have modAux : logAux_4 F + Real.log (2 * G) ≤ A := hActEq_2
  obtain ⟨tiA, hti, hValueHb⟩ := frobLim F (fun i => valueAux sc (c i)) G a A hG1Core
      ⟨tendstoAux_16, b', hb, hb'⟩ ha0 hHouseEqExpLeExp modAux
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aevalMemSubm_2) tiA
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have chooseBasisIndex_2 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have chooseBasisIndex_3 : ∀ j, s (e₃ j) = aevalMemSubm_2 j := fun j => by simp [s, e₃]
  have chooseBasisIndex : ∀ j, s (e₄ j) = tiA j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set AffineHeightSubfieldCond : ℝ := Real.exp (200 * l * X) with independentAux_2
  have hOneLeExpEq : 1 ≤ AffineHeightSubfieldCond := Real.one_le_exp (by positivity)
  have hsh : ∀ i, house ((s i : 𝓞 F) : F) ≤ AffineHeightSubfieldCond := by
    have hSumNeZero : 0 ≤ (l : ℝ) * X := by positivity
    have hLogEqLogLeLog_10 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hl2Aux (by linarith only [hX1])
    have singleIdentity : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hl2Aux]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hscAux i).1.trans (hg3.trans (Real.exp_le_exp.2 singleIdentity))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hLogHeightEqBy_6.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hSumNeZero]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExp F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hSmulNeZeroDistinct (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ AffineHeightSubfieldCond := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogEqLogLeLog_10, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hSumNeZero]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set ProjectiveVarietiesCond_4 : ℝ := AffineHeightSubfieldCond ^ (l + 1 + 1 + 3 * l + (l + 1)) with housePhase
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hsh, ?_⟩
  have hC0Aux : 0 ≤ C := by positivity
  refine ringOfIntegersBasis s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' expAux_163 C ProjectiveVarietiesCond_4 Λ (Real.exp_pos _) hC0Aux
    (houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh) ?_ finsuppSingle_53 hKC realAux_47 finrankAux_24
  intro Y ξ η hValueNonneg_21 hKBound_6 hξ
  obtain ⟨h, coneAux_47, hLogEqBy_16⟩ := valueLeFinrank s sc e₁ chooseBasisIndex_2 c G hG0Aux hc b' hb hb' Y ξ η hValueNonneg_21 hξ
  have hnd := valueGt_2 s sc e₁ chooseBasisIndex_2 k₂ hk₂ c G hG0Aux hc b' hb hb' tendstoAux_16 Y ξ η C hValueNonneg_21 hC0Aux hξ h hLogEqBy_16
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨coneAux_47, arithAllDegreesForm_37 hnd (by
    refine le_trans ?_ keyAux_7
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hKBound_6 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hC0Aux hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hAevalIffEval : ∀ J, |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * ProjectiveVarietiesCond_4) := by
    intro J
    have h1 := hLogEqBy_16 ((phaseAux s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := houseLePow s AffineHeightSubfieldCond hOneLeExpEq hsh J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phaseAux s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((phaseAux s ∅ J : 𝓞 F) : F)| +
          |Y ((phaseAux s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * ProjectiveVarietiesCond_4 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hValueNonneg_21 hC0Aux))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * ProjectiveVarietiesCond_4) := by ring
  refine ⟨h, traceRoundMap h fun x => ?_, hLogEqBy_16⟩
  obtain ⟨m, hm⟩ := traceLeFinrank_2 s sc e₁ chooseBasisIndex_2 aevalMemSubm_2 e₃ chooseBasisIndex_3 tiA e₄ chooseBasisIndex hdisj c G hG0Aux hc b'
    hb tendstoAux_16 h coneAux_47 ξ (η * (1 + C * ProjectiveVarietiesCond_4)) hAevalIffEval a hFinSuccEquivCEq hδ (2 ^ l * (Real.exp A + 2)) ProjectiveVarietiesCond_4
    (Real.exp (10 * l * A)) hCastAddEmb_2 (fun J =>
        (houseLePow aevalMemSubm_2 AffineHeightSubfieldCond hOneLeExpEq (fun j => chooseBasisIndex_3 j ▸ hsh (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeExpEq (by omega)))
    hValueHb x
  refine ⟨m, hm.trans (le_trans ?_ hAddLePow)⟩
  have hAddEq_168 : η * (1 + C * ProjectiveVarietiesCond_4) ≤ expAux_163 * (1 + C * ProjectiveVarietiesCond_4) :=
    mul_le_mul_of_nonneg_right hKBound_6 (by positivity)
  have hA0Core : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr
end Arithmetic.AllDegreesForm
end
end
