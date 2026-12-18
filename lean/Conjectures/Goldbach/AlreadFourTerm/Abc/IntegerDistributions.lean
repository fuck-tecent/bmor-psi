import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M02194 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
export APF.ResGeo (MSS prodMes Loc eventProb LocU Indep moveVar)
instance : MulAction ProjVarsAux smVarieties where
  smul g Z i := moveVar (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev coeffEqSupp (u : ℕ → ℕ) : unifOnA := fun i => (u i : ℤ)
namespace UFTopUnif
variable (R : UFTopUnif)
noncomputable def mvPIffHyperfilter (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def FilterRealCond (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def RealCond_2 (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | Z i ω ≠ Z' i ω}
def SameLaw {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (prodMes.map fun ω α => Z' α i ω)
noncomputable def logLeRk2 (z : ℕ → ℝ) : ℝ := R.mvPIffHyperfilter fun i => z i / R.J i
def FilterLogCond (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def LocMeasureCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLogCond (z α)) ∧
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i))
def MesUnif (Z : smVarieties) (z : ℕ → ℝ) : Prop := R.LocMeasureCond_2 (fun _ : Unit => Z) fun _ => z
def MeasureUniformOnCond_3 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (Q : σ → ℕ → ℕ) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def FilterExp2 (u : unifOnA) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def BelowA (Y : smVarieties) (N : ℕ → ℝ) : Prop := R.FilterRealCond fun i => prodMes.real {ω | N i < |(Y i ω : ℝ)|}
noncomputable def subA (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def ncardCard (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.subA i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.subA i).card
theorem tendstoNcardCard_2 : Tendsto (R.ncardCard Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [ncardCard]
theorem tendstoNcardCard_3 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.subA i).finite_toSet.subset fun P hP => hP.1)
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
def algMapGt : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendstoNcardCard_2
  sets_of_superset := R.tendstoNcardCard_3
  inter_sets := R.tendstoNcardCard
def filterPrimes : Filter (ℕ × Nat.Primes) := R.algMapGt.comap fun p => (p.1, p.2.1)
def MeasureUniformOnCond_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) : Prop :=
  (fun p : ℕ × ℕ => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.algMapGt]
    fun p => 1 / R.J p.1
def ProdRealCond {τ : Type} [Fintype τ] (Z : smVarieties) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω))
def RealZMODCond (Q : ℕ → ℕ) (Z Z' : smVarieties) : Prop := R.FilterRealCond fun i => prodMes.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def subfieldAux_2 {σ : Type} [Fintype σ] (Z : σ → smVarieties) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.FilterExp2 (coeffEqSupp (Q α))) →
    (∀ α, Q α = 1 ∨ R.logLeRk2 (fun i => Real.log (Q α i)) < t α) → R.MeasureUniformOnCond_3 Z Q
def FilterPrimesPrimes {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties)
    (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => eventProb fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterPrimes]
      fun p => 1 / R.J p.1
def ProjectiveVarietiesPairwiseCond {ι : Type} (H : ι → Set ProjVarsAux) : Prop :=
  ∃ (g : ProjVarsAux) (I : ι → ℕ → Finset MAI), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : sgEquiv).1 ω m = ω m}
end UFTopUnif
end APF.Ultralimits
end
/- P.M66599 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.ArHeights6
section Pi
variable {α : Type} [MeasurableSpace α] {σ τ : Type} [Fintype σ] [Fintype τ]
  (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
theorem measureEq_23 (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν :=
  (measurePreserving_eval (fun _ : Unit => ν) ()).map_eq
theorem measureEq_20 (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν :=
  (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi
section Box
end Box
end APF.Ultralimits.ArHeights6
end
/- P.M60024 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section IsCMConditionUniformBoundsCondition
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
end IsCMConditionUniformBoundsCondition
theorem realBound_5 {σ : Type} [Fintype σ] (Z Z' : σ → MSS → ℤ) :
    prodMes.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, prodMes.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)
open Classical in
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
theorem tendstoFilter : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJA.mono_left R.hU
theorem tendstoFilter_2 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.mvPIffHyperfilter f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem limsupReal {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.mvPIffHyperfilter f = x := h.limUnder_eq
private theorem tendstoMemIcc {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) ∧ 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendstoFilter.eventually_gt_atTop 0] with i a b hJA
    exact ⟨div_nonneg a hJA.le, (div_le_iff₀ hJA).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
    tendstoFilter_2 (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩
theorem FilterLogCond.valNonneg3 {z} (h : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem FilterLogCond.tendstoGtTop5 {z} (h : R.FilterLogCond z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
  (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).1
theorem FilterLogCond.valueNonneg_55 {z} (h : R.FilterLogCond z) : 0 ≤ R.logLeRk2 z ∧ R.logLeRk2 z < 2 :=
  ⟨(tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.1,
    (tendstoMemIcc h.valNonneg3 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem tEq_2 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logA17 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLogCond z ∧ R.logLeRk2 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, limsupReal h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendstoFilter.eventually_gt_atTop 0]
    with i hi hJA
  exact ((div_lt_iff₀ hJA).1 hi).le
private theorem FilterExp2.filterNonneg {u : unifOnA} (h : R.FilterExp2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJA
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJA))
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
theorem FilterExp2.mul {u v : unifOnA} (h : R.FilterExp2 u) (h' : R.FilterExp2 v) : R.FilterExp2 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hvAux
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem FilterExp2.exAlgClos {u : unifOnA} (h : R.FilterExp2 u) : R.FilterExp2 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem cGt (c : ℤ) : R.FilterExp2 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendstoFilter.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]
theorem zeroGt : R.FilterRealCond fun _ => 0 := isBigO_zero _ _
theorem FilterRealCond.add {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (h' : R.FilterRealCond δ') : R.FilterRealCond fun i => δ i + δ' i := IsBigO.add h h'
theorem FilterRealCond.algMapA6 {δ : ℕ → ℝ} (h : R.FilterRealCond δ) (c : ℝ) : R.FilterRealCond fun i => c * δ i := IsBigO.const_mul_left h c
theorem FilterRealCond.mprA {δ : σ → ℕ → ℝ} (h : ∀ α, R.FilterRealCond (δ α)) : R.FilterRealCond fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem FilterRealCond.mono' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.FilterRealCond δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem FilterRealCond.mono {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.FilterRealCond δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem FilterRealCond.congr' {δ δ' : ℕ → ℝ} (h : R.FilterRealCond δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.FilterRealCond δ' :=
  IsBigO.congr' h e EventuallyEq.rfl
theorem RealCond_2.reflA (Z : smVarieties) : R.RealCond_2 Z Z := by simpa [RealCond_2] using zeroGt
theorem RealCond_2.symm {Z Z'} (h : R.RealCond_2 Z Z') : R.RealCond_2 Z' Z := by simpa only [RealCond_2, ne_comm] using h
theorem RealCond_2.comp {Z Z' : σ → smVarieties} (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.RealCond_2 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (FilterRealCond.mprA h).mono (fun _ => measureReal_nonneg) fun i =>
    (realBound_5 (Z · i) (Z' · i)).trans' (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc))
theorem SameLaw.symm {Z Z' : σ → smVarieties} (h : R.SameLaw Z Z') : R.SameLaw Z' Z :=
  FilterRealCond.congr' h (Eventually.of_forall fun _ => absMesEq _ _)
theorem monoValueNonneg_3 {Z Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.RealCond_2 (Z α) (Z' α)) : R.SameLaw Z Z' :=
  (FilterRealCond.mprA h).mono (fun _ => valNonneg27 _ _) fun i =>
    (realBd3 (ResGeo.Loc.prodSubms (l · i)) (ResGeo.Loc.prodSubms (l' · i))).trans (realBound_5 (Z · i) (Z' · i))
theorem zeroGtCongrGt {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) : R.SameLaw (fun α => g • Z α) Z := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := prodMes) (msGt2 (l · i)) (msSm (g i)⁻¹)
  rw [mesEqInfPiEq] at h
  rw [h]
  exact (valEqZero39 _).symm
theorem LocMeasureCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.LocMeasureCond_2 Z' z :=
  ⟨l', h.2.1, (FilterRealCond.add hl.symm h.2.2).mono (fun _ => valNonneg27 _ _) fun _ => addBd17 _ _ _⟩
theorem LocMeasureCond_2.monoNonneg {Z Z' : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 Z' z) : R.SameLaw Z Z' :=
  (FilterRealCond.add h.2.2 h'.2.2).mono (fun _ => valNonneg27 _ _) fun _ =>
    (addBd17 _ _ _).trans_eq (congrArg _ (absMesEq _ _))
theorem LocMeasureCond_2.smul {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (g : ProjVarsAux) : R.LocMeasureCond_2 (fun α => g • Z α) z :=
  h.monoValueNonneg_2 (fun α i => (h.1 α i).locA (g i)) (zeroGtCongrGt h.1 g).symm
theorem LocMeasureCond_2.measureGt_2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => mes4 (z α i)).map (F i)) := by
  refine FilterRealCond.mono h.2.2 (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω α => Z α i ω) (Measure.pi fun α => mes4 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (msGt2 (h.1 · i))] at this
theorem LocMeasureCond_2.comp {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (e : τ ↪ σ) : R.LocMeasureCond_2 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ArHeights6.mes11, Function.comp_apply] using h.measureGt_2 fun _ x β => x (e β)⟩
theorem LocMeasureCond_2.addGtLog {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) : R.MesUnif (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩
theorem MesUnif.measureGt {Z z} (h : R.MesUnif Z z) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
  simpa only [ArHeights6.measureEq_23] using LocMeasureCond_2.measureGt_2 h fun _ x => x ()
theorem monoValueNonneg_4 {Z : smVarieties} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLogCond z)
    (h : R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i))) : R.MesUnif Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => valNonneg27 _ _) fun i => ?_⟩
  have := ciSupLeApplyLe (prodMes.map (Z i)) (mes4 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (msA (l i)), ArHeights6.measureEq_20] at this
theorem MesUnif.finEqRk {Z z} (h : R.MesUnif Z z) : R.BelowA Z fun i => Real.exp (z i) := by
  refine h.measureGt.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := realBd (prodMes.map (Z i)) (mes4 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (msA (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this
theorem LocMeasureCond_2.measureGtMono {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ProdRealCond (Z α) (Z ∘ e) := by
  have h₀ := h.measureGt_2 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measureGt_2 fun _ x => x α
  have h₂ := h.measureGt_2 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => valNonneg27 _ _) fun i => (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  rw [ArHeights6.mes18 _ α e he, absMesEq]
  exact prodLeAdd _ _ _ _
theorem ProdRealCond.comp {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.ProdRealCond Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ProdRealCond Z fun β i ω => f β i fun α => V α i ω := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
theorem zeroGtCongr {Z : smVarieties} {V : σ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) prodMes) : R.ProdRealCond Z V := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (msA (l i)).aemeasurable
    (msGt2 (l' · i)).aemeasurable).1 (h i), valEqZero39]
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
theorem existsProjectiveVarietiesReal {Z Z' : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : ∃ g : ProjVarsAux, ∀ α, R.RealCond_2 (g • Z α) (Z' α) := by
  choose g hg using fun i => realBd2 (ResGeo.Loc.prodSubms (h · i)) (ResGeo.Loc.prodSubms (h' · i))
  refine ⟨g, fun α => FilterRealCond.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)
private theorem measureEq_45 {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCond (w β)) :
    ∃ W : τ → smVarieties, R.LocMeasureCond_2 W w ∧ (∀ i, prodMes.map (fun ω β => W β i ω) = Measure.pi fun β => mes4 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) prodMes := by
  choose W hl hPowEqMatrix hi using fun i => locEqMeasure (ResGeo.Loc.prodSubms (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hPowEqMatrix, hi⟩
  simpa only [hPowEqMatrix, valEqZero39] using zeroGt
theorem indepFunGt {Z : σ → smVarieties} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLogCond w) :
    ∃ W : smVarieties, R.MesUnif W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) prodMes := by
  obtain ⟨W, hW, -, hi⟩ := measureEq_45 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.addGtLog (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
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
  have max18 := msGt2 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) prodMes :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := ciSupLeApplyLe (prodMes.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => mes4 (y γ i)).prod (Measure.pi fun β => mes4 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (divisorsImageInr.prodMk max18), ArHeights6.mesId15,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map divisorsImageInr.aemeasurable max18.aemeasurable).1 hind, hPowEqMatrix] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((prodLeAdd _ _ _ _).trans_eq (by rw [valEqZero39, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl
private def subgroupSubgroupEquiv (I : Finset MAI) : Subgroup sgEquiv where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)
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
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable (R : UFTopUnif)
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
private theorem oneLeCard_5 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.subA i).card :=
  (tendstoFilter.eventually_ge_atTop 1).and (R.powLeCard_13.filter_mono R.hU)
private theorem cardStrictBound_8 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.subA i).card := by
  filter_upwards [R.oneLeCard_5] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]
private theorem primeAux_17 {i P : ℕ} (h : P ∈ R.subA i) : P.Prime := (Finset.mem_filter.1 h).2
private theorem tendstoIff_5 {A : Set (ℕ × ℕ)} : A ∈ R.algMapGt ↔ Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl
open Classical in
private noncomputable def filterAux_10 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.subA i).filter fun P => (i, P) ∉ A
private theorem filterIff_17 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.filterAux_10 A i ↔ P ∈ R.subA i ∧ (i, P) ∉ A := by
  simp [filterAux_10]
private theorem ncardCardEqFilter (A : Set (ℕ × ℕ)) (i : ℕ) : R.ncardCard A i = ((R.filterAux_10 A i).card : ℝ) / (R.subA i).card := by
  rw [ncardCard, ← Set.ncard_coe_finset (R.filterAux_10 A i)]
  simp only [← R.filterIff_17, Finset.setOfPred_mem]
private theorem powNonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.ncardCard A i := by
  unfold ncardCard
  positivity
private theorem aMembership_36 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.subA i, (i, P) ∈ A) :
    A ∈ R.algMapGt := by
  refine R.tendstoIff_5.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hmiss : R.filterAux_10 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.filterIff_17.1 hP).2 (hi P (R.filterIff_17.1 hP).1)
  simp [ncardCardEqFilter, hmiss]
instance : R.algMapGt.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendstoIff_5.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.cardStrictBound_8.mono fun i hi => ?_)
    have hmiss : R.filterAux_10 ∅ i = R.subA i := Finset.ext fun P => by simp [filterIff_17]
    rw [ncardCardEqFilter, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
instance : R.filterPrimes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.algMapGt :=
    R.aMembership_36 (Eventually.of_forall fun _ _ hP => R.primeAux_17 hP)
  obtain ⟨p, hCoeffMemComap, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hCoeffMemComap⟩
theorem tendstoFilter_4 : Tendsto Prod.fst R.algMapGt (R.U : Filter ℕ) := fun _ hS =>
  R.aMembership_36 (mem_of_superset hS fun _ hi _ _ => hi)
theorem tendstoFilterPrimes : Tendsto Prod.fst R.filterPrimes (R.U : Filter ℕ) := R.tendstoFilter_4.comp tendsto_comap
theorem aMembershipEventuallyMem : ∀ᶠ p in R.algMapGt, p.2 ∈ R.subA p.1 := R.aMembership_36 (Eventually.of_forall fun _ _ hP => hP)
theorem prLePow {i P : ℕ} (h : P ∈ R.subA i) (hJA : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hupAux : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.primeAux_17 h, Nat.ceil_le.1 h1, hupAux, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hupAux.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this
theorem filterPrimesIffPrime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterPrimes, q p) ↔ ∀ᶠ p in R.algMapGt, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [filterPrimes, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2
theorem tendstoIffSqueezeZeroNotMem (suppLeLog : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ δ i * (R.subA i).card) :
    ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_ hδ)
  filter_upwards [h, R.cardStrictBound_8] with i hi hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.filterIff_17.1 hP).2
private theorem tendstoConstNhdsDivAtTopNotMem (suppLeLog : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIffSqueezeZeroNotMem suppLeLog (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendstoFilter) ?_
  filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
  have hJA : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
  calc ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.subA i).card := mul_le_mul_of_nonneg_left hIcoInclusion.2 (by positivity)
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
theorem filterPrimes_2 (u : unifOnA) (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filterPrimesIffPrime.2 ((R.logLeSubm2 u hu h0).mono fun _ hp _ => hp)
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
private theorem tendstoGtLog_24 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diffExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendstoFilter
  refine Tendsto.congr' ?_ (by simpa using hconst.add (diffExp.const_mul 10))
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring
private theorem addLePow_98 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1, tendstoFilter.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num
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
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits
section General
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
end General
section Box
private theorem expNonneg6 (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le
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
private theorem ncardLe {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2 : ((Set.Ico a (a + d)).ncard : ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have : (S.ncard : ℤ) ≤ d := by omega
  exact_mod_cast this
private theorem mesLeExp10 {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    fderivEqAdd (mes4 z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have h0 := expNonneg6 z
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (unifLeNcard (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact expLeIcc z
theorem isProbabilityMeasureMeasure_2 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (mesAux10 z u) := by
  have := isProbMeasMeas (u := u) (by exact_mod_cast hu)
  infer_instance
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
theorem recombinedLawBound (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    fderivEqAdd ((mesAux10 z u).map fun c => (u : ℤ) * c.1 + c.2) (mes4 z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := isProbMeasEqMeas z hu
  rw [← h₁, Measure.map_map Measurable.of_discrete Measurable.of_discrete, absMesEq]
  have : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id :=
    funext fun x => Int.mul_ediv_add_emod x u
  rwa [this, Measure.map_id]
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
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
theorem fEq_5 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem mulOneDivIsBigOReflGt (C : ℝ) : R.FilterRealCond fun i => C / R.J i := by
  simpa only [mul_one_div, FilterRealCond] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
theorem valuePos_18 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendstoFilter.eventually_gt_atTop 0
theorem expGt_6 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.FilterRealCond fun i => 2 * u i / Real.exp (z i) := by
  refine fEq_5 (mulOneDivIsBigOReflGt 2) (fun i => by positivity) ?_
  filter_upwards [hu, valuePos_18] with i h hJA
  rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
  linarith
theorem locIff_2P1483 {Z : smVarieties} {z} : R.MesUnif Z z ↔
    (∀ i, Loc (Z i)) ∧ R.FilterLogCond z ∧ R.FilterRealCond fun i => fderivEqAdd (prodMes.map (Z i)) (mes4 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [mes26 (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [mes26 (l _)] using h⟩
def MesProd (R : UFTopUnif) (Z : smVarieties) (z : ℕ → ℝ) (V : τ → smVarieties) : Prop :=
  R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, fun β => V β i ω)) ((mes4 (z i)).prod (prodMes.map fun ω β => V β i ω))
theorem fEqLocIff {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (hi : R.ProdRealCond Z V) : MesProd R Z z V := by
  refine fEq_5 (hi.add (locIff_2P1483.1 h).2.2) (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
  refine (addBd17 _ ((prodMes.map (Z i)).prod (prodMes.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using prodLeAdd (prodMes.map (Z i)) (mes4 (z i)) (prodMes.map fun ω β => V β i ω) (prodMes.map fun ω β => V β i ω)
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
theorem prodBound_5 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : MSS → α} {V : MSS → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    fderivEqAdd (prodMes.map fun ω => (f (Z ω), V ω)) (p'.prod (prodMes.map V)) ≤
      fderivEqAdd (prodMes.map fun ω => (Z ω, V ω)) (p.prod (prodMes.map V)) + fderivEqAdd (p.map f) p' := by
  refine (addBd17 _ _ _).trans (add_le_add (discreteSpaceLe (l.evalEqZero l') (Prod.map f id) (p.prod (prodMes.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' (prodMes.map V) (prodMes.map V)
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
theorem optionFinCases_2 {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y) (h : R.ProdRealCond X fun _ : Unit => Y) :
    R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
end APF.Ultralimits.IdxDiscrete
end
/- P.M43777 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
section Index
variable {σ : Type} [Fintype σ]
theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
variable [DecidableEq σ] {q : ℕ} [NeZero q]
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
theorem primeAux_13 : ∀ᶠ p in R.algMapGt, p.2.Prime := by
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 1)] with p h hJA
  exact (R.prLePow h hJA).1
theorem primesIff_2 {f g : ℕ × ℕ → ℝ} :
    f =O[R.algMapGt] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterPrimes] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.filterPrimesIffPrime]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, primeAux_13] with p hp hP using hp hP
theorem primesIff {Z : σ → smVarieties} : R.MeasureUniformOnCond_2 Z ↔
    (fun p : ℕ × Nat.Primes => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => mesAux6 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterPrimes] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact primesIff_2
theorem powLeExp_9 : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) := by
  rw [R.filterPrimesIffPrime]
  have diffExp := (Real.tendsto_log_atTop.comp (tendstoFilter (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 2), R.tendstoFilter_4.eventually diffExp]
    with p h hJA hl _
  have hP := (R.prLePow h (by linarith)).2.2.1
  have hJ0Aux : 0 < R.J p.1 := by linarith
  have h11Aux : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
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
theorem filterPrimesIsUnit {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.filterPrimes_2 u hu h0] with p hp
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left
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
/- P.M07047 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
abbrev sm16 := MSS → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]
def castGtNeSec (Z : σ → sm16) : Measure (σ → ℤ) := prodMes.map fun ω α => Z α ω
def LocMes (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) ≤ π
def Sized (X : sm16) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (prodMes.map X) (mes4 x) ≤ π
def saMvP (Z Z' : σ → sm16) (π : ℝ) : Prop := eventProb (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def MesEquiv (Z : σ → sm16) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (prodMes.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => mesAux6 (Q α : ℤ)) ≤ π
def submodAux_21 (g : sgEquiv) (Z : σ → sm16) : σ → sm16 := fun α => moveVar g (Z α)
def sm42 [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (β χ : ℤ) : σ → sm16 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def DependsMes (V : τ → sm16) (w : τ → ℝ) (I' : Finset MAI) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MAI)) ∧ castGtNeSec V = Measure.pi fun β => mes4 (w β)
def ZMod2 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) : Prop :=
  LocU (fun ω α => E α ω) ∧ eventProb (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p
end Arithmetic.E
end
end
/- P.M28661 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
private theorem succAddEq3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
private theorem add487 (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, succAddEq3, add52, Nat.cast_succ]
theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanList u N) (spanList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanList, succBoxMem] using h0
  | succ n =>
    rw [add487, add487]
    exact distLeR3 n fun i hi => h i (Nat.lt_succ_of_le hi)
end Cone
section G
variable {X : Type} [MulAction MixRen X] {Γ Δ Θ : Type}
variable [MetricSpace X] [RMA X] [CAT0 X]
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
theorem projEqRenamingZEq {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end
/- P.M68071 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
theorem distEqSub_2 {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : DetBy Z' Z) :
    dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z' := by
  rw [intIoi, radiusentropy h, radiusentropy (h.rootConjecture h'), coneDetermined h h']
  ring
end APF.ResGeo
end
end
/- P.M40893 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
theorem actEqU {g : MixRen} {I J : Finset MAI} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepSubspsOn PathP.FSF W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_step_eq_step_move g x a hx, on.moveEqX hg hd]
theorem moveEq_3 {I : Finset MAI} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.genCl (stepSubspsOn PathP.FSF W.F I) Unit) : RenamingDisjoint I y := fun g _ hg hd =>
  L2F.ext (funext fun t =>
    FMS.appEqS_3 (W.rank_act g Unit) (fun _ hU => actEqU hg hd.symm hU) (h t))
variable [W.IsDense]
end APF.ResGeo
end
end
/- P.M61676 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem addGt_9 {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i)) (hi : R.ProdRealCond Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BelowA (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.MesUnif (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ProdRealCond (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨loc68, hz, -⟩ := locIff_2P1483.1 h
  have locFinrankCondition := fun i => ResGeo.Loc.prodSubms fun β => l β i
  refine MesProd.measureFEq ?_ (fun i => ((loc68 i).evalEqZero (locFinrankCondition i)).comp fun c => c.1 + f i c.2) l hz
  refine fEq_5 (IsBigO.add (fEqLocIff h hi) (IsBigO.add (mulOneDivIsBigOReflGt (2 * |C|)) hb)) (fun _ => valNonneg27 _ _) ?_
  filter_upwards [valuePos_18] with i hJA
  refine (measureBound_3 (loc68 i) (locFinrankCondition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJA, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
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
    (add_le_add le_rfl (recombinedLawBound _ hu.1))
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
theorem subfieldAux_2.comp {Z : σ → smVarieties} {t} (h : R.subfieldAux_2 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.subfieldAux_2 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hinAux : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hcaseA : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h1Impl : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h1Impl (fun α => ?_) fun α => ?_
  · refine fEq_5 h' (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbMeasMeas (u := Q' α i) (by exact_mod_cast h1Impl α i)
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
section SubmodCond_2
variable [DecidableEq σ] [DecidableEq τ]
theorem zModLePow {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (h : R.MeasureUniformOnCond_2 Z) : ∃ E, R.FilterPrimesPrimes Z E := by
  choose E hE hEImpl using fun p : ℕ × Nat.Primes =>
    zLeMes (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    fEq_5 (primesIff.1 h) (fun _ => valNonneg6 _) (Eventually.of_forall hEImpl)⟩
theorem FilterPrimesPrimes.primesIffFEq {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) : R.MeasureUniformOnCond_2 Z :=
  primesIff.2 (fEq_5 h.2 (fun _ => valNonneg27 _ _) (h.1.mono fun p hp => measureNeZMod (fun α => l α p.1) hp))
theorem FilterPrimesPrimes.comp {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (e : τ ↪ σ) : R.FilterPrimesPrimes (Z ∘ e) fun p => E p ∘ e :=
  fEqValueNonnegGt h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem FilterPrimesPrimes.smul {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) :
    R.FilterPrimesPrimes (fun α => g • Z α) fun p α => moveVar (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.locA (g p.1), fEq_5 h.2 (fun _ => valNonneg6 _) (h.1.mono fun p hp => ?_)⟩
  exact (ResGeo.locE2 (g p.1) ((hp.1.evalEqZero (ResGeo.Loc.prodSubms fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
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
end SubmodCond_2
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
theorem MeasureUniformOnCond_2.comp {Z : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.MeasureUniformOnCond_2 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := zModLePow l h
  exact (hE.comp e).primesIffFEq fun β => l (e β)
theorem MeasureUniformOnCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.MeasureUniformOnCond_2 Z' := by
  refine primesIff.2 (fEq_5 ((IsBigO.comp_tendsto hl.symm R.tendstoFilterPrimes).add (primesIff.1 h))
    (fun _ => valNonneg27 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := mesBd2 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (prodMes.map fun ω α => Z α p.1 ω)
  rwa [mesMapGt (ResGeo.Loc.prodSubms fun α => l α p.1)] at this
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
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
theorem addBound_339 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : fderivEqAdd (p.map f) q ≤ ε) (h' : fderivEqAdd (q.map g) r ≤ ε') : fderivEqAdd (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := ciSupLeApplyLe (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (addBd17 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')
theorem uniformOnEq {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, unifEqNcard hA,
    unifEqNcard (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]
variable [Countable α] [Countable β] [Countable γ]
omit [Countable γ] in
theorem prodBound_20 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ fderivEqAdd (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' q q
theorem prodBound_23 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ fderivEqAdd (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using prodLeAdd p p (q.map f) q'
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
end General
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
theorem measureBound_4 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    fderivEqAdd (p.map fun x => (m - x) % Q) (mesAux6 Q) ≤ fderivEqAdd (p.map fun x => x % Q) (mesAux6 Q) := by
  have := isProbMeasMeas hQ
  have h := addBound_339 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (fderivEqAdd · _) (measureEq_44 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (valEqZero39 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]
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
  have h₅ := (prodBound_20 _ _ (mes4 (y - Real.log c)) _).trans (recombinedLawBound (x + Real.log c) hc)
  have h := addBound_339 (addBound_339 (addBound_339 (addBound_339 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith
theorem measureLeExp_7 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (mes4 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : fderivEqAdd (((mes4 (x + Real.log c)).prod (mes4 (y - Real.log c))).map Prod.fst)
      (mes4 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, valEqZero39]
  simpa only [add_zero] using addBound_339 (measureLeExp_9 x y hc hac) h₁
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
def liE (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)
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
/- P.M38983 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
variable {R : UFTopUnif}
theorem primeLtOne {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendstoFilterPrimes.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩
theorem subsingletonElimAux_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → smVarieties} {E}
    (h : @UFTopUnif.FilterPrimesPrimes R σ _ d Z E) : @UFTopUnif.FilterPrimesPrimes R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h
theorem tendstoGtLog_6 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterPrimes (𝓝 0) := by
  have hJA := UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hJA
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hJA.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hJA.eventually_ge_atTop 1, IdxDiscrete.powLeExp_9 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp
theorem tendstoGtTop18 {D : ∀ p : ℕ × Nat.Primes, MSS → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterPrimes, Loc (D p))
    (h : (fun p => eventProb fun ω => D p ω ≠ 0) =O[R.filterPrimes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => ResGeo.H (D p)) R.filterPrimes (𝓝 0) := by
  have small : Tendsto (fun p => eventProb fun ω => D p ω ≠ 0) R.filterPrimes (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (eventProb fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.filterPrimes (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendstoGtLog_6.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => ResGeo.valNonneg20 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using ResGeo.binBd2 hp 0
theorem tendstoGtFilterPrimes {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') :
    Tendsto (fun p => ResGeo.H fun ω => E p () ω - E' p () ω) R.filterPrimes (𝓝 0) := by
  refine tendstoGtTop18 ((h.1.and h'.1).mono fun p hp => (hp.1.1.evalEqZero hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine IdxDiscrete.fEq_5 (h.2.add h'.2) (fun _ => IdxDiscrete.valNonneg6 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])
end APF.Ultralimits.IsBigAsymptotics
end
/- P.M73340 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
private def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))
private theorem scalarEqReal (y z : A.M.F) : A.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl
private theorem stepEqSupEqEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relOver9 ℓ y' z' c = relOver9 ℓ y z (θ c) := by
  simp only [relOver9, L2F.stepEq_34 θ hφ hy hz h, hy, hz, h]
  exact supEq_10 _ (fun a => A.realize ℓ (y.step a ⊓ z.step (θ c - a))) hφ
private theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).adjTop ℓ := by
  classical
  rw [relOver9, InrInlH3.adjTop, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
private theorem scalarEqIoc2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjTop ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).adjTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le
theorem scalarColumnImageEq_6 (y z : A.M.F) (c c' : ℝ) : A.scalarIm ℓ (y.shift c) (z.shift c') = A.scalarIm ℓ y z := by
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.natAbsEqStep c) (z.natAbsEqStep c') fun a b => by simp; ring
  simp only [scalarEqReal, h]
  exact integral_sub_right_eq_self (fun a => (relOver9 ℓ y z a).toReal) (c + c')
theorem scalarColumnImageEq_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarIm ℓ (ξ • y) (ξ • z) = ξ * A.scalarIm ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', RMA.zero_smul', scalarEqIoc2 ℓ one_pos StepLog.aevalIff StepLog.aevalIff]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (L2F.stepBd hξ y) (L2F.stepBd hξ z) fun a b => sub_div a b _
  simp only [scalarEqReal, h]
  exact (Measure.integral_comp_div (fun a => (relOver9 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])
end AGG
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
include d
open AGG
end ArakDeg
end APF
end
end
/- P.M45441 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem atTopAux_17 : ∀ᶠ C in atTop, d.InlBd C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gsRealA) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
theorem mes4 : ∀ᶠ C in atTop, d.LogLog C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
variable (ν : CharZeroInj A) {S : A.M.Sub ι}
end ArakDeg
end APF
end
end
/- P.M87397 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
theorem boundedDegreeMvPoly_7 (n : v.T.toLatSys.X) : v.b 0 n = 0 := by
  simpa using v.natAbsEqMul 0 0 0 n
theorem subLeDist_20 (y y' z z' : L2F 𝔏) :
    v.b y (v.isUnitIffEval z) - v.b y' (v.isUnitIffEval z') ≤ dist y y' * radius z + radius y' * dist z z' := by
  have intE : ∀ w, v.intE (v.isUnitIffEval w) = 0 := fun w => (v.intgIdL w w).2.1
  have h₁ := (v.intgIdL y y').2.2.2.2 (v.isUnitIffEval z) L2Pt.o (intE z) v.intEqZero
  have h₂ := (v.intgIdL y' 0).2.2.2.2 (v.isUnitIffEval z) (v.isUnitIffEval z') (intE z) (intE z')
  rw [v.valEqZero16, v.valEqZero16, v.dist5] at h₁
  rw [v.boundedDegreeMvPoly_7, v.boundedDegreeMvPoly_7] at h₂
  have e₁ : dist y.negShift y'.negShift * radius z.negShift ≤ dist y y' * radius z :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y y') (L2F.rBd2 v.totalRank_eq_one z) (valNN _) dist_nonneg
  have e₂ : dist y'.negShift (0 : L2F 𝔏).negShift * dist (v.isUnitIffEval z) (v.isUnitIffEval z') ≤ radius y' * dist z z' :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y' 0) (v.distBd26 z z') dist_nonneg (valNN _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end GeoPlace
namespace AGG
variable {A : AGG}
theorem valueEqZero_725 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logInt ℓ u y z = 0 := by
  rw [logInt, h, Nat.cast_zero, ((A.pl ℓ).intgIdL z z).2.2.2.1, GeoPlace.valEqZero16, mul_zero]
theorem hasSumGtMvPoly (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logInt ℓ u y z) (A.mvP4 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logInt ℓ 0 y z = 0 := fun ℓ => valueEqZero_725 (padicValInt.zero) y z
    simpa only [mvP4, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [mvPEqSum2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    valueEqZero_725 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z
theorem mvPolyLeLog_2 (u : ℤ) (y y' z z' : A.M.F) :
    A.mvP4 u y z - A.mvP4 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * radius z + radius y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSumGtMvPoly u y z).sub (hasSumGtMvPoly u y' z'))
    ((hasInt u).mul_right _)
  have h := (A.pl ℓ).subLeDist_20 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [val3, RMA.distE, NNReal.coe_natCast] at h
  rw [logInt, logInt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
theorem mvPolyEqZero_22 (u : ℤ) (z : A.M.F) : A.mvP4 u 0 z = 0 := by
  simp only [mvP4, logInt, GeoPlace.boundedDegreeMvPoly_7, mul_zero, finsum_zero]
theorem mvPolyLeLog_4 (u : ℤ) (y z : A.M.F) : |A.mvP4 u y z| ≤ Real.log |(u : ℝ)| * (radius y * radius z) := by
  have h₁ := mvPolyLeLog_2 u y 0 z z
  have h₂ := mvPolyLeLog_2 u 0 y z z
  rw [mvPolyEqZero_22, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [radius]; linarith, by rw [radius]; linarith⟩
theorem mvPolyLog_2 {v' u : ℤ} (hvAux : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mvP4 (v' * u ^ r) y z - A.mvP4 u y w| ≤
      Real.log |(v' : ℝ)| * (radius y * radius z) + Real.log |(u : ℝ)| * (radius y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logInt ℓ (v' * u ^ r) y z - A.logInt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (radius y * radius z) +
        Real.log ℓ * padicValInt ℓ u * (radius y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hvAux (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        Nat.multiplicity_pow, mul_comm]
    rw [logInt, logInt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have opTgt : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * radius z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [RMA.distE, ← mul_smul, dist_smul_smul_eq_abs_sub, dist_comm _ w, radius]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).subLeDist_20 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).subLeDist_20 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left opTgt (valNN y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSumGtMvPoly (v' * u ^ r) y z).sub (hasSumGtMvPoly u y w)
  have bound := ((hasInt v').mul_right (radius y * radius z)).add
    ((hasInt u).mul_right (radius y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end AGG
end APF
end
end
/- P.M34102 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm.IntStep
variable {K : Type} [Field K] {M : FMS.{0} K} {z : M.F} {r r' : ℕ}
end BinFm.IntStep
namespace AGG.SmSmH2
variable {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}
theorem lam2 (h : A.SmSmH2 lam c y) (le : c ≤ c') : A.SmSmH2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lam2 (Nat.mul_le_mul_right _ le)⟩
theorem box (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c' z) : A.SmSmH2 lam (c + c') fun J => (APF.RMA.box (y J) (z J)) :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.castBox (hz J).2⟩
theorem valStrictBd (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) : A.SmSmH2 lam c fun J => A.toGsGeo.actFil (g J) (y J) :=
  fun J => ⟨(hy J).1.valStrictBd _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SMS.Hom.appEqTop _), (congrArg _ (hy J).2.2.2).trans (SMS.Hom.appEqBot _)⟩
theorem const (A : AGG) (lam : ℕ → ℕ) : A.SmSmH2 lam 1 fun J => L2F.const (lam J) := fun J => by
  refine ⟨by simpa only [L2F.natAbsEqConst] using IsFinGenerated.aevalIff.natAbsA (lam J), .lowLeRfl (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [L2F.constEqBot, this]
  · exact fun a ha => L2F.constEqTop2 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => L2F.constEqBot3 (by simpa using ha)
theorem exComputableCase (h : A.SmSmH2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowS c := by
  refine ((h J).2.exComputableCase.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end AGG.SmSmH2
theorem L2F.stepEq_33 {L : Type*} [CRL L] {n : ℕ} (hn : n ≠ 0) (y : L2F L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [L2F.stepBd (by simpa using hn)]
  simp
end APF
end
end
/- P.M11882 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
open RMA
section Lattice
variable {L : Type*} [CRL L]
private theorem natAbsBound_10 (x : L2F L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate a ≤ (x.truncate b).shift δ := fun c => by
  rw [L2F.natAbsEqStep, L2F.stepE, L2F.stepE]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le
theorem distLeSub (hm : totalRank L = 1) (x : L2F L) (a b : ℝ≥0) : dist (x.truncate a) (x.truncate b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using L2F.distLeMul4 (abs_nonneg _) (natAbsBound_10 x h₁ h₂) (natAbsBound_10 x h₂ h₁)
theorem existsFilter_2 (a : ℝ≥0) : (0 : L2F L).truncate a = 0 := (L2F.antiA.mono a.coe_nonneg).lamE2
theorem dist7 (hm : totalRank L = 1) (x : L2F L) : dist x x.negShift = |x.mom1| := by
  rw [dist_comm, L2F.negShift, L2F.dist14 hm, abs_neg]
theorem subZeroLattice (hm : totalRank L = 1) {x : L2F L} {r : ℝ} (h : x.LowS r) (hr : 0 ≤ r) :
    |x.mom1| ≤ r := by
  have := L2F.subLeDist2 hm x 0
  rw [L2F.valEqZero6, sub_zero] at this
  exact this.trans (h.filterLeB hr hm.le)
end Lattice
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ}
theorem lowCeilLe (h : BinFm.IntStep y ρ) (n : ℕ) : BinFm.IntStep (y.truncate n) n := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [L2F.stepE, NNReal.coe_natCast, low, high, ← h.1 a]
theorem lamE2 (h : BinFm.IntStep y ρ) : y.truncate ρ = y := L2F.LowS.lamE2 h.exComputableCase
end OneMod
section HyperbolicPoints
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F}
theorem distBd29 {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ y', A.IsFinGenerated y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := matE7 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, ?_, ?_,
    ((lowCeilLe hy n).natAbsA _).lam2 ?_⟩
  · rw [natAbs5]
    exact d.negLeNegMonoLe xEqZero n
  · have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
      have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
        rw [L2F.negShift, L2F.natAbsE]; congr 1; ring
      rw [e, L2F.dist14 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
      refine (L2F.distBd2 hm _ _).trans ((distLeSub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega
end HyperbolicPoints
end APF.Ultralimits.TransIsLtOne
end
end
/- P.M41166 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ} (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L) (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity) (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ} (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
private theorem bound [NeZero B] {I : Fin B → Finset MAI} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Impl : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastSeparable
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem atTopAux_11 : ∀ᶠ C in atTop, d.SgPrimes C := by
  obtain ⟨C₀, box, C0⟩ := (d.mes4.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_) (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
end ArakDeg
end APF
end
end
/- P.M44652 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
def logDiscr_7 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)
def arithmeticAux_66 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)
theorem oneLeLogDiscr (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr_7 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr_7
  linarith
theorem blockSizePos (k : ℕ) : 0 < blockSize k := by
  unfold blockSize primitiveElementConstant
  positivity
theorem powLeBlockSize (k : ℕ) : k ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ kappa1 k k + normFormConstant k + primitiveElementConstant k := by
    have : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2
structure NumFieldPolyRankNullData (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  hNatDegreeEqD : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  norm2 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  hPrimitiveElementConstantBound : intHt Δ ≤ primitiveElementConstant d * logDiscr_7 F
  hCoeffLePrimitiveElementConstant : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ primitiveElementConstant d * logDiscr_7 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  hLogBound_22 : ∀ x a, intHt (co x a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
def evalNe2 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))
def mvPolyAux_367 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf
def NullSubfieldCond_2 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ' i)) τ' γ'
      (fun j _ => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z') G = 0
def NullSubfieldCond_5 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end
