import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits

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

/- P.M94441 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 要求LocMes。 -/
def SubmCond_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ e : τ ↪ σ, LocMes (Z ∘ e) (z ∘ e) π
/-- 要求SizedCore。 -/
def SubmSizedCond_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ α, SizedCore (Z α) (z α) π
/-- 要求LocMes。 -/
def SubmSubgroupEquivCond_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ g : APF.Ultralimits.sgEquiv, LocMes (submAux_21 g Z) z π
/-- 要求LocMes。 -/
def SubmLocCond_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → (∀ α, Loc (Z' α)) → saMvP Z Z' π' → LocMes Z' z (π + π')
/-- 要求saMvP。 -/
def SubmCond_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, saMvP (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π
/-- 要求指数的上界。 -/
def SubmSizedCond_2 : Prop := ∀ (X : sm16) (x π : ℝ), SizedCore X x π →
    eventProb (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π
/-- 要求LocMes。 -/
def SubmDependsOnCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMes (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))
/-- 要求所需的V存在。 -/
def SubmDisjointCond : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MAI) (w : τ → ℝ),
  ∃ (V : τ → sm16) (I' : Finset MAI), Disjoint I I' ∧ DependsMes V w I'
/-- 要求LocMes。 -/
def SubmDisjointCond_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → sm16) (w N : τ → ℝ) (I I' : Finset MAI),
  DependsMes V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MAI)) →
      (∀ α, DependsOn (Z α) (I : Set MAI)) →
  LocMes Z z π → (∀ β, 0 ≤ N β) → eventProb (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMes (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))
/-- 要求所需的g存在。 -/
def SubmDependsOnCond_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (I : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → (∀ α, DependsOn (Z' α) (I : Set MAI)) →
      fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : APF.Ultralimits.sgEquiv, Renaming g.1 I ∧ saMvP (submAux_21 g Z) Z' π
/-- 要求所需的g存在。 -/
def SubmLocCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) Z' π
/-- 要求所需的g存在。 -/
def SubmSizedCond : Prop := ∀ (X : sm16) (x π : ℝ), SizedCore X x π → 0 ≤ x →
  ∃ g : APF.Ultralimits.sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π
/-- 要求MesEquiv。 -/
def SubmExpCond : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MesEquiv Z Q (π + ∑ α, if Q α =
      1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (π : ℝ),
  (∀ α, Loc (Z α)) → MesEquiv Z (fun _ => q) π → ∃ E, ZModCond q Z E π
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (I K : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → MesEquiv Z (fun _ => q) π →
  ∃ (E : σ → MSS → ZMod q) (I' : Finset MAI), Disjoint K I' ∧
      (∀ α, DependsOn (E α) ((I : Set MAI) ∪ I')) ∧ ZModCond q Z E π
/-- 要求ZModCond。 -/
def NeZeroSubmCond_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → sm16)
    (E : σ → MSS → ZMod q)
  (p π : ℝ), ZModCond q Z E p → saMvP Z Z' π → ZModCond q Z' E (p + π)
/-- 要求ZModCond。 -/
def NeZeroSubmCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ),
  ZModCond q Z E p → (∀ α, Loc (Z α)) → ∀ g : APF.Ultralimits.sgEquiv, ZModCond q (submAux_21 g Z) (fun α => moveVar g (E α)) p
/-- 要求ZModCond。 -/
def NeZeroSubmCond_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) (Y : τ → sm16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZModCond q Z E p → Function.Surjective Φ →
      (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZModCond q Y (fun β ω => Φ (fun α => E α ω) β) p
/-- 要求ZModCond。 -/
def NeZeroSubmCond_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZModCond q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZModCond q (sm42 Z α γ β χ) (Function.update E α fun ω =>
      (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E' : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZModCond q (sm42 Z α γ β χ) E' p →
  ∃ E, ZModCond q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω
/-- 要求差的上界。 -/
def NeZeroSubmCond_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E E' : σ → MSS → ZMod q)
  (p p' : ℝ), ZModCond q Z E p → ZModCond q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q
/-- 要求saMvP。 -/
def SubmCond_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π → saMvP Z' Z π
/-- 要求saMvP。 -/
def ZSubmCond : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → sm16) (π π' : ℝ), saMvP Z Z' π →
    saMvP Z' Z'' π' → saMvP Z Z'' (π + π')
/-- 要求ZModCond。 -/
def NeZeroSubmCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p p' : ℝ),
  ZModCond q Z E p → p ≤ p' → ZModCond q Z E p'
/-- 要求ZModCond。 -/
def NeZeroSubmCond_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ), ZModCond q Z E p → ∀ e : τ ↪ σ,
      ZModCond q (Z ∘ e) (E ∘ e) p
/-- 要求saMvP。 -/
def SubmSubgroupEquivCond_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ) (g : APF.Ultralimits.sgEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → saMvP Z Z' π → saMvP (submAux_21 g Z) (submAux_21 g Z') π
/-- 要求乘积恒等式。 -/
def SubgroupEquivSubmCond_2 : Prop := ∀ {σ : Type} (g g' : sgEquiv) (Z : σ → sm16), submAux_21 (g * g') Z = submAux_21 g (submAux_21 g' Z)
/-- 要求LocMes。 -/
def SubmCond_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ), LocMes Z z π →
    π ≤ π' → LocMes Z z π'
/-- 要求LocMes。 -/
def SubmExpCond_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMes (sm42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))
/-- 要求所需的g存在。 -/
def SubmSubgroupEquivCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → LocMes Z' z π' → ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) Z' (π + π')
/-- 要求SubmCond_46等条件同时成立。 -/
def SubmCondZSubm : Prop :=
  SubmCond_46 ∧ SubmSizedCond_3 ∧ SubmSubgroupEquivCond_9 ∧ SubmLocCond_6 ∧ SubmCond_30 ∧ SubmSizedCond_2 ∧ SubmDependsOnCond_2 ∧ SubmDisjointCond ∧
      SubmDisjointCond_2 ∧ SubmSubgroupEquivCond_8 ∧ SubgroupEquivSubmCond_2 ∧
  SubmDependsOnCond_4 ∧ SubmLocCond_5 ∧ SubmSizedCond ∧ SubmExpCond ∧ NeZeroSubmCond_6 ∧ NeZeroSubmCond_12 ∧ NeZeroSubmCond_4 ∧ NeZeroSubmCond_7 ∧ NeZeroSubmCond_8 ∧
      NeZeroSubmCond_5 ∧
  NeZeroSubmCond_10 ∧ NeZeroSubmCond_9 ∧ SubmCond_29 ∧ ZSubmCond ∧ NeZeroSubmCond_2 ∧ NeZeroSubmCond_11 ∧ SubmCond_55 ∧ SubmExpCond_3 ∧ SubmSubgroupEquivCond_5
end Arithmetic.E
end
end

/- P.M51753 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明IsProbabilityMeasure。 -/
theorem isProbabilityMeasureAux_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
/-- 由msGt2推出IsProbabilityMeasure。 -/
theorem isProbMeasAux3 {σ : Type} [Fintype σ] {Z : σ → sm16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) :=
  isProbabilityMeasureAux_2 (msGt2 l)
/-- 改写后证明SubmCond_46。 -/
theorem unfoldMeasure : SubmCond_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := msGt2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => mes4 ((z ∘ e) b)) =
      (Measure.pi fun α => mes4 (z α)).map (fun x b => x (e b)) :=
    (mes11 (fun α => mes4 (z α)) e).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写后证明SubmSizedCond_3。 -/
theorem unfoldMeasure_2 : SubmSizedCond_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := msGt2 h.1
  have h1 : prodMes.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : mes4 (z α) = (Measure.pi fun α => mes4 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => mes4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写后证明该结论。 -/
theorem locSubm : SubmSubgroupEquivCond_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e : castGtNeSec (submAux_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2
/-- 用反证法证明SubmLocCond_6。 -/
theorem locProductSubms : SubmLocCond_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbMeasAux3 h.1
  have := isProbMeasAux3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBd17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => mes4 (z α))
  linarith [h.2]
end Arithmetic.E.inrE
end
end

/- P.M33282 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete
/-- 逐点验证DependsOn。 -/
theorem dependsOnGtUniv {ρ : Type} {Z : ρ → sm16} {I : Finset MAI}
    (h : ∀ α, DependsOn (Z α) (I : Set MAI)) :
    DependsOn (fun ω α => Z α ω) (I : Set MAI) := by
  intro x y hxy
  exact funext fun α => h α hxy
/-- 由indepFunA推出prodMes.map恒等式。 -/
theorem prodEq_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MSS → Γ} {g : MSS → Δ}
    {I I' : Finset MAI}
    (hf : DependsOn f (I : Set MAI)) (hg : DependsOn g (I' : Set MAI)) (hd : Disjoint I I') :
    prodMes.map (fun ω => (f ω, g ω)) = (prodMes.map f).prod (prodMes.map g) :=
  (indepFunA (APF.ResGeo.indepA hf hg hd)).map_prod_eq_prod_map_map
    (msA ⟨I, hf⟩).aemeasurable (msA ⟨I', hg⟩).aemeasurable
/-- 借助单调性证明和式的上界。 -/
theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (w N : τ → ℝ)
    (locAux_68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) :
    fderivEqAdd (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
             ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := locAux_68.evalEqZero natural2
  have hLocEqSubmSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (msA hLocEqSubmSubfield)]
    rfl
  have hUnivGtGood : (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
    rw [map_measureReal_apply (msA submoduleSubfield_3) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hUnivGtGood]
  refine prodLeReal (Measure.pi fun β => mes4 (w β)) (Measure.pi fun β => mes4 (w β))
    (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvAux => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hvAux ⟨β, h⟩
  have e : (Measure.pi fun β => mes4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β
/-- 逐点验证和式的上界。 -/
theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (locAux_68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)))
    (hc : fderivEqAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) ≤ π)
    (hUnivGtGood : prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} ≤ π') :
    fderivEqAdd (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
             (Measure.pi fun i => mes4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := locAux_68.evalEqZero natural2
  have liftAux_8 : Loc fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) :=
      (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => mes4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCond PosDefCond FinrankCondition w N locAux_68 natural2 locFinrankCondition hN hind
  have h2 := ciSupLeApplyLe (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
      (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) g
  have e1 : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))).map g =
      prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i := by
    rw [Measure.map_map Measurable.of_discrete (msA liftAux_8)]
    rfl
  have e2 : (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
    calc (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g
        = ((P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (msA submoduleSubfield_3)]
          rfl
  have e3A : Measure.pi (fun i => mes4 (Sum.elim z w i)) =
      ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [hh, hP, ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeApplyLe ((prodMes.map IsIntegralSubgroupCond).prod P) ((Measure.pi fun α => mes4 (z α)).prod P) h
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3A]
  have h5 := addBd17 (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
      (((prodMes.map IsIntegralSubgroupCond).prod P).map h)
    (((Measure.pi fun α => mes4 (z α)).prod P).map h)
  linarith
/-- 逐点验证SubmDisjointCond_2。 -/
theorem derivationDetLaw : SubmDisjointCond_2 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  have der3 := dependsOnGtUniv hZImpl
  have detLaw := dependsOnGtUniv hY
  have mvPolyAux_44 := dependsOnGtUniv hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set MAI) := by
    intro x y hxy
    exact Prod.ext (der3 hxy) (detLaw hxy)
  have hind := prodEq_52 mvPolyAux_44 dA hd.symm
  have hVl : (prodMes.map fun ω β => V β ω) = Measure.pi fun β => mes4 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResGeo.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) =
        prodMes.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, der3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolyAux_44⟩ hN hind hc.2 hUnivGtGood
end Arithmetic.E.inrE
end
end

/- P.M46824 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
namespace SubmZModCond_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由Function.update构造updateAux_8。 -/
def updateAux_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
/-- 逐点定义zMod_72。 -/
def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
/-- 按条件分段定义zMod41。 -/
def zMod41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
/-- 由c.1构造zMod_9。 -/
def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod41 α (0, c.2)), c.2)
/-- 分情形证明zMod41恒等式。 -/
theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod41, zMod_72]
  · simp [zMod41, zMod_72, hβ]
/-- 逐点验证zMod_72恒等式。 -/
theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    zMod_72 α (updateAux_8 α f x) = zMod_9 α f (zMod_72 α x) := by
  refine Prod.ext ?_ ?_
  · show updateAux_8 α f x α = x α + f (zMod41 α (0, fun b => x b))
    rw [updateAux_8, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [zMod41, hi']
  · funext b
    show updateAux_8 α f x b = x b
    rw [updateAux_8, Function.update_of_ne b.2]
/-- 逐点验证fderivEqAdd的上界。 -/
theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  have h := ciSupLeApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h
/-- 改写后证明Measure.pi恒等式。 -/
theorem measureEq_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => mes4 (z β)).map (zMod_72 α) =
      (mes4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => mes4 (z β)).map (fun x => x α) = mes4 (z α) :=
    (measurePreserving_eval (fun β => mes4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => mes4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 (fun β => mes4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h
/-- 用外延性验证指数为零。 -/
theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp
end SubmZModCond_19
open SubmZModCond_19
/-- 分情形证明SubmDependsOnCond_2。 -/
theorem inlInrAbsNonneg : SubmDependsOnCond_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := msGt2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (castGtNeSec Z).map (updateAux_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateAux_8]
    · simp [updateAux_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateAux_8 α f)) ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) ≤ π :=
    (ciSupLeApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f))
      (Measure.pi fun β => mes4 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)).map (zMod_72 α) =
        ((Measure.pi fun β => mes4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureEq_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measureEqZero_3 _
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α))
        (Measure.pi fun b : {b // b ≠ α} => mes4 (z b))
      (fun w x => x + f (zMod41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (zMod41 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [zMod41, (Real.exp_pos _).le]
          · simpa [zMod41, hβ] using hw' ⟨β, hβ⟩
        refine (mesLeExp2 (z α) (f (zMod41 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (addBd17 _ _ _).trans (add_le_add h1 h2)
end Arithmetic.E.inrE
end
end

/- P.M48256 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits
/-- 由prodMes.real推出eventProb的上界。 -/
theorem addBound_33 (A B : MSS → Prop) : eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  show prodMes.real {ω | A ω ∨ B ω} ≤ prodMes.real {ω | A ω} + prodMes.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)
/-- 分情形证明NeZeroSubmCond_4。 -/
theorem zModAddBound : NeZeroSubmCond_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩
/-- 由hl推出NeZeroSubmCond_7。 -/
theorem locZMod_2 : NeZeroSubmCond_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩
/-- 用反证法证明NeZeroSubmCond_8。 -/
theorem zModCongrF : NeZeroSubmCond_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs), ?_⟩
  refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)
/-- 分情形证明NeZeroSubmCond_5。 -/
theorem polynomialZMod_2 : NeZeroSubmCond_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (sm42 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42]
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  have H := zModCongrF q Z E p (sm42 Z α γ β χ) _ h (IdxDiscrete.surjPoly hNeA hu _) hZImpl
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8]
    · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
  rw [hE]
  exact H
/-- 分情形证明NeZeroSubmCond_10。 -/
theorem hbExistsRightInv_2 : NeZeroSubmCond_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (sm42 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42, Function.update_apply, hNeA.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  refine ⟨fun δ ω => IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zModCongrF q (sm42 Z α γ β χ) E' p Z _ h (IdxDiscrete.surjPoly hNeA hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IdxDiscrete.poly8, Function.update_apply, hNeA.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
/-- 逐点验证NeZeroSubmCond_11。 -/
theorem zModAddMonoidHom_3 : NeZeroSubmCond_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl
end Arithmetic.E.inrE
end
end

/- P.M22894 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 由π'推出SubmCond_55。 -/
theorem submCond_36 : SubmCond_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩
/-- 整理多项式得SubmExpCond_3。 -/
theorem keyMemComplSingletonIff_2 (haddAux : SubmDependsOnCond_2) : SubmExpCond_3 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := haddAux Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _))
  have e1 : sm42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [sm42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key
/-- 由定义得该结论。 -/
theorem arithAux_260 : SubgroupEquivSubmCond_2 := by
  intro σ g g' Z
  rfl
/-- 由h1推出SubmCondZSubm。 -/
theorem arithSubmCond (h1 : SubmCond_46) (h2 : SubmSizedCond_3) (h3 : SubmSubgroupEquivCond_9) (h4 : SubmLocCond_6) (h5 : SubmCond_30)
    (h6Aux : SubmSizedCond_2)
    (h7 : SubmDependsOnCond_2) (h8Aux : SubmDisjointCond) (h9Aux : SubmDisjointCond_2) (h10Aux : SubmSubgroupEquivCond_8) (h11Core : SubmDependsOnCond_4)
    (h12 : SubmLocCond_5)
    (h13 : SubmSizedCond) (depCond_6 : SubmExpCond) (dep131 : NeZeroSubmCond_6) (exp148 : NeZeroSubmCond_12) (depAux_132 : NeZeroSubmCond_4)
    (memComplSingletonIff_4 : NeZeroSubmCond_7)
    (memComplSingletonIff_6 : NeZeroSubmCond_8) (memComplSingletonIff : NeZeroSubmCond_5) (h21 : NeZeroSubmCond_10) (memComplSingletonIff_2 : NeZeroSubmCond_9) (h23 : SubmCond_29) (zModCastHom_3 : ZSubmCond)
    (memComplSingletonIff_5 : NeZeroSubmCond_2)
    (memComplSingletonIff_7 : NeZeroSubmCond_11) (memComplSingletonIff_3 : SubmSubgroupEquivCond_5) : SubmCondZSubm :=
  ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, arithAux_260, h11Core, h12, h13, depCond_6, dep131, exp148, depAux_132, memComplSingletonIff_4,
      memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submCond_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩
end Arithmetic.E
end
end

/- P.M27668 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete Arithmetic.E
/-- 由hl推出NeZeroSubmCond_6。 -/
theorem arithElimInr_3 : NeZeroSubmCond_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := APF.Ultralimits.IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩
/-- 逐点验证NeZeroSubmCond_12。 -/
theorem zModDependsOn : NeZeroSubmCond_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := APF.ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOnEq_3 : DependsOn E₀ ((I ∪ J : Finset MAI) : Set MAI) :=
    (APF.ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MAI) : Set MAI) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubm : Loc fun ω α => Z α ω % (q : ℤ) := (APF.ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := dist12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := APF.ResGeo.renamingBd hDependsOnEq_3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val : ℤ))
        (prodMes.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubm) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := APF.ResGeo.ExpDep.dependsOn5 hg hDependsOnEq_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α,
    dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩
end Arithmetic.E.inrE
end
end

/- P.M05779 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
open Classical in
/-- 分情形证明prodMes.map恒等式。 -/
theorem measureEq_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MSS → ∀ β, ArHeights6.box (w β)}
    (hE : APF.ResGeo.LocU E) :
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
open Classical in
/-- 由Nonempty推出SubmDisjointCond。 -/
theorem boxMeasureEq : SubmDisjointCond := by
  intro τ _ I w
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := APF.ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureEq_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArHeights6.box (w β)) : ℤ)) (hDepPos_3 h)
end Arithmetic.E.inrE
end
end

/- P.M67283 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明NeZeroSubmCond_9。 -/
theorem hELoc : NeZeroSubmCond_9 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have h1 : ResGeo.Loc (E α) := ResGeo.Loc.comp hE.1.1 (fun v => v α)
  have h2 : ResGeo.Loc (E' α) := ResGeo.Loc.comp hEImpl.1.1 (fun v => v α)
  have hloc : ResGeo.Loc (fun ω => E α ω - E' α ω) := (h1.evalEqZero h2).comp (fun x => x.1 - x.2)
  have binBd := ResGeo.binBd2 hloc 0
  rw [ZMod.card] at binBd
  set r := ResGeo.eventProb (fun ω => E α ω - E' α ω ≠ 0) with aevalCoeff_6
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ ResGeo.prodMes.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ ResGeo.eventProb (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          ResGeo.eventProb (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diffExp : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diffExp
  linarith
end Arithmetic.E.inrE
end
end

/- P.M48325 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明SubmCond_30。 -/
theorem unfoldLeTrans : SubmCond_30 := by
  intro σ τ _ Z Z' π h f
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))
/-- 改写后证明SubmSizedCond_2。 -/
theorem keyMeasure : SubmSizedCond_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBd (prodMes.map X) (mes4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete,
      measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht
/-- 由Z'推出SubmCond_29。 -/
theorem unfoldLeTrans_2 : SubmCond_29 := by
  intro σ _ Z Z' π h
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩
/-- 分情形证明ZSubmCond。 -/
theorem zUnfold : ZSubmCond := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold saMvP at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IdxDiscrete.mesSmLe
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}
/-- 由p'推出NeZeroSubmCond_2。 -/
theorem arithElimInr_2 : NeZeroSubmCond_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩
end Arithmetic.E.inrE
end
end

/- P.M85853 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 由g.1.symm构造submAux_313。 -/
def submAux_313 (g : sgEquiv) : MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g
/-- 改写后证明该结论。 -/
theorem submReal : SubmSubgroupEquivCond_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : prodMes.map (submAux_313 g) = prodMes := mesEqInfPiEq g⁻¹
  have hs : {ω | ∃ α, submAux_21 g Z α ω ≠ submAux_21 g Z' α ω} =
      (submAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : prodMes.real ((submAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      prodMes.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submAux_313 g).map_apply, hP]
  unfold saMvP eventProb at h ⊢
  rw [hs, he]
  exact h
end Arithmetic.E.inrE
end
end

/- P.M77414 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 化简后证明SubmExpCond。 -/
theorem unfoldHQ : SubmExpCond := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MesEquiv
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => mes4 (z α))).trans ?_
  refine add_le_add ht ((measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)
end Arithmetic.E.inrE
end
end

/- P.M22940 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 汇集cPair等数据。 -/
structure MetricSpaceMatrixSlData {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] (ι : X → Y) : Prop where
  cPair : ∀ x z, RMA.cPair (ι x) (ι z) = cPair x z
namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] [CAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h
omit [CAT0 Y] in
/-- 改写后证明幂恒等式。 -/
theorem powEqRk (x : X) : RMA.radius (ι x) ^ 2 = MetricCone.cPair x x := by rw [← matEqPow, h.cPair]
omit [CAT0 Y] in
/-- 改写后证明RMA.radius恒等式。 -/
theorem radius (x : X) : RMA.radius (ι x) = radius x := by
  rw [← sq_eq_sq₀ (valNN _) dist_nonneg, h.powEqRk, MetricCone.powEqRk]
omit [CAT0 Y] in
/-- 改写后证明距离恒等式。 -/
theorem distEq_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, h.powEqRk, h.powEqRk, h.cPair, MetricCone.distsub]
omit [CAT0 Y] in
/-- 改写后证明两项为零。 -/
theorem aevalIff : ι 0 = 0 := iffEqZeroDist.1 (by rw [h.radius, Ultralimits.radius, dist_self])
/-- 整理多项式得两项恒等式。 -/
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, intIoi, val3, mul_pow, matE2, h.powEqRk,
    h.powEqRk, h.cPair, MetricCone.matrixEq_90, MetricCone.mat9]
  ring
/-- 由线性关系推出box恒等式。 -/
theorem box (x z : X) : ι ((APF.Ultralimits.MetricCone.box (x) (z))) = (APF.RMA.box (ι x) (ι z)) := by
  have e : RMA.radius ((APF.RMA.box (ι x) (ι z))) ^ 2 = MetricCone.cPair ((APF.Ultralimits.MetricCone.box (x) (z))) ((APF.Ultralimits.MetricCone.box (x) (z))) := by
    rw [powEqMat, h.powEqRk, h.powEqRk, h.cPair, MetricCone.hMatrixEq]
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [e, h.powEqRk])) ?_
  rw [e, h.cPair, h.cPair, MetricCone.hMatrixEq, MetricCone.matE ((APF.Ultralimits.MetricCone.box (x) (z))), MetricCone.matE ((APF.Ultralimits.MetricCone.box (x) (z)))]
  linarith [MetricCone.hMatrixBound_8 x x z, MetricCone.hMatrixBound_8 z x z, MetricCone.matE x z]
end MetricSpaceMatrixSlData
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.LimitDegree R.U u S.lam)
/-- 化简后证明距离恒等式。 -/
theorem distEq_111 {x z : S.filterAux_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z)
    (sl : S.A.SmSmH2 S.lam c y) (sl' : S.A.SmSmH2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCast.lamAux_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCast.lamAux_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')
set_option maxHeartbeats 1000000 in
/-- 改写后证明所需的ι存在。 -/
theorem mvPolyEqAeval_6 : ∃ ι : S.X → L2F P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).negShift = ι x) ∧
    ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBddGtFm a), ∃ y c, S.RepresentsFn y x.1.1 ∧ S.A.SmSmH2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBd : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distEq_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseAux_11.lipschitzWith_extend evalBd).continuous
  have val : ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y →
      S.denseAux_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseAux_11.extend_eq evalBd.continuous ⟨x, mem⟩, ← dist_eq_zero, distEq_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RMA.cPair (S.denseAux_11.extend _ p.1) (S.denseAux_11.extend _ p.2))
      (g := fun p => cPair p.1 p.2) (contGtMat.comp (cont.prodMap cont)) MetricCone.contGtMat
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (h.tendstoGtLim h')
  · have mean : Continuous (L2F.mom1 : L2F P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, L2F.distE12 P.v.totalRank_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.denseAux_11.extend (fun x => P.cls (r x)) x).mom1 = 0 := by
      refine continuousExtOnEq (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [L2F.negShift, zero, neg_zero, L2F.natAbsEqX]
end IndepH
end APF.Ultralimits
end
end

/- P.M97878 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 由mk_one推出Continuous。 -/
theorem continuousAux_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')).continuous
/-- 改写后证明差的上界。 -/
theorem subLeDist_10 (y y' : L2F 𝔏) {n} (hn : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o hn v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBd2 v.totalRank_eq_one y y') dist_nonneg)
/-- 由of_dist_le'推出Continuous。 -/
theorem continuousGt_16 {n} (hn : v.intE n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Pt.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeoPlace
namespace Ultralimits.IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.LimitDegree R.U u S.lam)
/-- 取该量为{n ∈ P.v.B | P.v.intE n = 0}。 -/
abbrev IntegralEqPrimesCarrier : Type := {n ∈ P.v.B | P.v.intE n = 0}
/-- 由n.2.1推出属于P.v.B。 -/
theorem integralEqMembership (g : ProjVarsAux) (n : IntegralEqPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.intE n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralEqEq g _).trans n.2.2⟩
/-- 给出MulAction的实例。 -/
instance : MulAction ProjVarsAux (IntegralEqPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralEqMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)
/-- 给出IsIsometricSMul的实例。 -/
instance : IsIsometricSMul ProjVarsAux (IntegralEqPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩
/-- 逐点定义haveIAux_3。 -/
def haveIAux_3 (ι : S.X → L2F P.𝔏) : S.LimitPlace :=
  haveI := P.v.integralEqEq_5.iccI
  { B := IntegralEqPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.intMem _, (P.v.intgIdL (ι x) (ι x)).2.1⟩
    limTop := fun x n => P.v.b (ι x) n.1 }
variable {P} {ι : S.X → L2F P.𝔏} (h : MetricSpaceMatrixSlData ι) (negShift : ∀ x, (ι x).negShift = ι x)
  (val : ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y)
include h negShift val in
/-- 用外延性验证haveIAux_3。 -/
theorem haveIAux_5 : (haveIAux_3 P ι).ColumnAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distEq_32).continuous
  have base : ((haveIAux_3 P ι).ν 0).1 = L2Pt.o := by
    change P.v.isUnitIffEval (ι 0) = L2Pt.o
    rw [h.aevalIff, P.v.intEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjVarsAux) (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGsGeo.actFil (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valStrictBd g).1 (T2SpaceCeilNatCast.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousAux_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousAux_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.intgIdL (ι x) (ι y)).1.trans_eq (by rw [negShift, negShift, h.distEq_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIAux_3 P ι).ν 0).1 = _
    rw [base, P.v.dist5, negShift, h.radius]
  · have := P.v.distZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralEqEq_5.haveIAux p q ht] at this
  · change P.v.b (ι x) ((haveIAux_3 P ι).ν 0).1 = 0
    rw [base, P.v.valEqZero16]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2F.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 (g • p).2.2).comp (cont.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.sumCongrEq c y g _ sl]
  · have := (P.v.intgIdL (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [negShift, negShift, h.distEq_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matEqDist (ι x) (ι z)).1
    rwa [negShift, negShift, h.cPair] at this
  · have := (P.v.matEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [negShift, h.radius, ← base] at this
include h val in
/-- 沿滤子验证haveIAux_3。 -/
theorem haveIAux_4 : LogBoundInlCondFilterRepData u (haveIAux_3 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.lamEq_17 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.lamEq_17 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.naturalAux_18 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.isUnitIffEval (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.lamEq_17 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.lamEq_17 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι ((APF.Ultralimits.MetricCone.box (x) (z)))) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamAux_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepH
end APF
end
end

/- P.M68204 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由线性关系推出所需的c存在。 -/
private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.logLeRk2 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.logLeRk2 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lamLePow_3, (UFTopUnif.FilterExp2.filterGtLog h.2.1).1.eventually_const_lt (half_lt_self pos),
    UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi diffExp hJA
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJA] at diffExp
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [valSr.u] at diffExp
  linarith
/-- 分情形证明所需的v存在。 -/
theorem existsValRingInf (u : ℕ → ℕ) : ∃ v : S.LimitPlace, (valSr.inf u).SrLam R → v.ColumnAxioms ∧ LogBoundInlCondFilterRepData u v := by
  by_cases h : (valSr.inf u).SrLam R
  · obtain ⟨P⟩ := S.d.lamAux_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, negShift, val⟩ := mvPolyEqAeval_6 P
    exact ⟨haveIAux_3 P ι, fun _ => ⟨haveIAux_5 hι negShift val, haveIAux_4 hι val⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

/- P.M96674 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfDistEqIsIsometricSMul
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
section SrcSrc
variable (u : ℕ → ℕ)
/-- 取filter2为dAt S.A (u i)。 -/
private abbrev filter2 (i : ℕ) : MetDep S.A := dAt S.A (u i)
variable {S u}
/-- 要求coordA恒等式。 -/
private def ArithRelativeFormCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolyAevalCond) : Prop := ∀ i ℓ, (q i).coordA ℓ = n i ℓ.1
/-- 整理多项式得S.logFactorization恒等式。 -/
private theorem ArithRelativeFormCarrier.logFactorizationEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q n) (h' : ArithRelativeFormCarrier q' n')
    (i : ℕ) : S.logFactorization u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsLtOne.lamEq_14, div_pow, PiLpEvalIffCarrier.distEqSm, logFactorization, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', sm112]
  ring
/-- 整理多项式得对数恒等式。 -/
private theorem ArithRelativeFormCarrier.tagsE {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, sm112]
  ring
/-- 由定义得algMap。 -/
private theorem indepCond_5 : ArithRelativeFormCarrier (S := S) (u := u) (fun _ => .algMap) fun _ _ => L2Pt.o := fun _ _ => rfl
/-- 改写后证明IntegralEqFilterCond。 -/
private theorem ArithRelativeFormCarrier.bddIntegralEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q.val n)
    (intE : ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) : S.IntegralEqFilterCond u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨intE, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorizationEqLam indepCond_5]
  exact pow_le_pow_left₀ (by positivity) hi 2
/-- 改写后证明所需的q存在。 -/
private theorem IntegralEqFilterCond.inlCondEq_3 {n : S.MvPolyAevalCond} (h : S.IntegralEqFilterCond u n) : ∃ q : sm22 S (S.filter2 u), ArithRelativeFormCarrier q.val n := by
  obtain ⟨intE, C, hC⟩ := h
  have coords : ArithRelativeFormCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => intE i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorizationEqLam indepCond_5] at hi
  exact Real.le_sqrt_of_sq_le hi
open Classical in
/-- 按条件分段定义subfieldFilter。 -/
private def subfieldFilter (n : S.MvPolyAevalCond) : sf3 S (S.filter2 u) :=
  if h : S.IntegralEqFilterCond u n then separationQuotientUltrafilter.mk h.inlCondEq_3.choose else separationQuotientUltrafilter.mk sm22.algMap
/-- 用外延性验证subfieldFilter恒等式。 -/
private theorem ArithRelativeFormCarrier.subfieldFilterEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q.val n) (hn : S.IntegralEqFilterCond u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlCondEq_3.choose_spec i ℓ).trans (h i ℓ).symm)
/-- 化简后证明所需的n存在。 -/
private theorem mvPEqSz (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolyAevalCond, ArithRelativeFormCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valEqZero7 (u i) then (q i).coordA ⟨ℓ, h⟩ else L2Pt.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralEqEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).intEqZero]
/-- 改写后证明subfieldLam。 -/
private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms) :
    SurjTendstoLogFactorizationRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
    obtain ⟨n, h, intE⟩ := mvPEqSz q.val
    exact ⟨n, h.bddIntegralEq intE, h.subfieldFilterEq (h.bddIntegralEq intE)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    obtain ⟨q', h'⟩ := hn'.inlCondEq_3
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorizationEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    have h' : ArithRelativeFormCarrier (q.actFil g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralEq fun i ℓ => (S.A.intE3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact subfieldEqEq g q
  inlCond_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArithRelativeFormCarrier (submAux_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bddIntegralEq fun i ℓ => ((S.A.pl ℓ).intgIdL _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterEq hn]
    exact (congrArg (subfieldAux_6 H) e).trans (subfieldEqSubm H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    rw [h.subfieldFilterEq hn]
    change Tendsto _ _ (𝓝 (lamAux_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsE (y i) i).symm
end SrcSrc
/-- 分情形证明所需的v存在。 -/
theorem existsValRingFin (u : ℕ → ℕ) :
    ∃ v : S.LimitPlace, ∃ pt : S.MvPolyAevalCond → v.B, (valSr.fin u).SrLam R → v.ColumnAxioms ∧ SurjTendstoLogFactorizationRepData u v pt := by
  by_cases h : (valSr.fin u).SrLam R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms := h.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

/- P.M38207 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 定义surjIffVal的取值规则。 -/
def surjIffVal : valSr → S.LimitPlace
  | .fin u => (S.existsValRingFin u).choose
  | .inf u => (S.existsValRingInf u).choose
/-- 由S.existsValRingFin构造mvPEqEval。 -/
def mvPEqEval (u : ℕ → ℕ) : S.MvPolyAevalCond → (S.surjIffVal (.fin u)).B := (S.existsValRingFin u).choose_spec.choose
/-- 由choose_spec推出S.surjIffVal。 -/
theorem finAux_3 {u} (h : (valSr.fin u).SrLam R) : SurjTendstoLogFactorizationRepData u (S.surjIffVal (.fin u)) (S.mvPEqEval u) :=
  ((S.existsValRingFin u).choose_spec.choose_spec h).2
/-- 由choose_spec推出S.surjIffVal。 -/
theorem infAux_3 {u} (h : (valSr.inf u).SrLam R) : LogBoundInlCondFilterRepData u (S.surjIffVal (.inf u)) := ((S.existsValRingInf u).choose_spec h).2
/-- 验证S.surjIffVal。 -/
theorem bGt : ∀ {𝔭 : valSr}, 𝔭.SrLam R → (S.surjIffVal 𝔭).ColumnAxioms
  | .fin u, h => ((S.existsValRingFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValRingInf u).choose_spec h).1
/-- 取u₀为⌈Real.exp (R.J i)⌉₊。 -/
def u₀ (R : UFTopUnif) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
/-- 取对数定义infLog。 -/
def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjIffVal (.inf (u₀ R))).limTop y
  ((S.surjIffVal (.inf (u₀ R))).ν ((R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepH
end APF.Ultralimits
end
end

/- P.M96899 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 由1推出Tendsto。 -/
theorem valSr.SrLam.tendstoGtLog {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1
/-- 由h.1.mono推出对数为正。 -/
theorem valSr.SrLam.logPos_7 {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 验证S.lam的上界。 -/
theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_14 {𝔭 : valSr} (h : 𝔭.SrLam R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_17 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp
variable {S}
/-- 由tendstoGtLam推出Tendsto。 -/
theorem RepresentsFn.tendstoGtLam_23 {x : S.X} {y} (h : S.RepresentsFn y x.1) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (radius x)) := (RepresentsFn.tendstoGtLam h).1
/-- 由tendstoGtDist推出Tendsto。 -/
theorem RepresentsFn.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := RepresentsFn.tendstoGtDist h h'
/-- 由hy推出所需的y存在。 -/
theorem inlCondEqSupportMonomial_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.RepresentsFn y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlCondEqSupportMonomial (a := c) (x := x) (lam5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this
/-- 由S.filterMemLam推出属于S.isBddGtFm。 -/
theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.truncate a x ∈ S.isBddGtFm (2 * a) := S.filterMemLam a x.1 x.2
namespace LimitPlace.ColumnAxioms
variable {v : S.LimitPlace} (h : v.ColumnAxioms)
include h
/-- 化简后证明v.limTop为零。 -/
theorem valueEqZero_242 (p : v.B) : v.limTop 0 p = 0 := by
  simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 0 p
/-- 由线性关系推出差的上界。 -/
theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limTop x p - v.limTop y q ≤ dist x y * dist p (v.ν 0) + radius y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [radius]
  linarith
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limTop (x a) (p a)) l (𝓝 (v.limTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (radius x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limTop x₀ p₀))
    (by simpa using up.const_add (v.limTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), radius] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]
/-- 由mk_one推出Continuous。 -/
theorem continuousAux_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous
/-- 由tendstoGtLam_9推出Tendsto。 -/
theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limTop (S.truncate a y) (v.ν (ξ • S.truncate a z))) atTop (𝓝 (v.limTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousAux_24.tendsto _).comp
    ((MetricCone.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end LimitPlace.ColumnAxioms
end IndepH
end APF.Ultralimits
end
end

/- P.M08528 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace IndepH
/-- 由mem_subtype推出属于valEqZero7。 -/
theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
/-- 用外延性验证valEqZero7恒等式。 -/
theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valEqZero7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm
/-- 改写后证明属于valEqZero7。 -/
theorem logEq_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]
/-- 由hp推出Squarefree。 -/
theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree
variable {R : UFTopUnif} (S : IndepH R)
/-- 逐点定义factorizationAux。 -/
abbrev factorizationAux (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolyAevalCond :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
/-- 改写后证明Tendsto。 -/
theorem tendstoFactorization {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {x z : S.X} {y y'} (hy : S.RepresentsFn y x.1)
    (hy' : S.RepresentsFn y' z.1) : Tendsto (S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finAux_3 h).inlCond_2 x y hy
  obtain ⟨b', e'⟩ := (S.finAux_3 h).inlCond_2 z y' hy'
  rw [e, e']
  exact (S.finAux_3 h).distEqPow _ _ b b'
/-- 改写后证明S.logFactorization恒等式。 -/
theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y') i =
      (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactorization]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationAux, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]
/-- 改写后证明S.logFactorization的上界。 -/
theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesAux_25 : Nat.Primes} (hP : P i = primesAux_25) (matrixInr : ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesAux_25).isUnitIffEval (y i)) ((S.A.pl primesAux_25).isUnitIffEval (y' i))) :
    S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y') i ≤ S.logFactorization P (S.factorizationAux P y) (S.factorizationAux P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesAux_25 := Real.log_pos (by exact_mod_cast primesAux_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesAux_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logEq_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)
/-- 沿滤子验证valSr.fin。 -/
theorem finGt_2 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i)) : (valSr.fin fun i => (ℓ i : ℕ)).SrLam R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)
/-- 分情形证明所需的P存在。 -/
theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ≤
        dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesAux_25 : Nat.Primes, 2 ≤ u i → primesAux_25 ∈ valEqZero7 (u i) ∧ ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesAux_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesAux_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesAux_25, h₀⟩ := (valEqZero7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesAux_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactorization h (S.inlCondRep x) (S.inlCondRep z))
    (S.tendstoFactorization (finGt_2 h mem) (S.inlCondRep x) (S.inlCondRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2
end IndepH
end APF.Ultralimits
end
end

/- P.M08401 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
/-- 由线性关系推出d.primesLog的上界。 -/
theorem ArakDeg.logBound_292 {A : AGG} (d : ArakDeg A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).intE (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y ρ) (hz : BinFm.IntStep z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D ((APF.RMA.box (y) (z))) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b ((APF.RMA.box (y) (z))) (n a ℓ)) := by
  classical
  have my := suppMonomialIff.2 hy
  have idealMvPolynomial := suppMonomialIff.2 hz
  have part := (d.summGtLog2 one_pos xEqZero sr8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.scalarBd3 one_pos xEqZero sr8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)
namespace Ultralimits
/-- 定义idealNeZero的取值规则。 -/
def valSr.idealNeZero : valSr → ℕ → Finset Nat.Primes
  | .fin u, i => IndepH.valEqZero7 (u i)
  | .inf _, _ => ∅
/-- 定义finInf_6的取值规则。 -/
def valSr.finInf_6 : valSr → ℝ
  | .fin _ => 1
  | .inf _ => 0
/-- 验证Disjoint。 -/
theorem valSr.LinearIndependentCond_2.filterDisjoint {R : UFTopUnif} : ∀ {𝔭 𝔮 : valSr}, 𝔭.LinearIndependentCond_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepH.primeFactorsIff_2.1 h₁) (IndepH.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 改写后证明所需的n存在。 -/
theorem tendstoGtLog_23 : ∀ {𝔭 : valSr}, 𝔭.SrLam R → ∀ p : (S.surjIffVal 𝔭).B, ∃ n : S.MvPolyAevalCond,
    (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.RepresentsFn y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjIffVal 𝔭).limTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finAux_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [valSr.finInf_6, one_mul]
    exact S.tendstoGtLam_14 h ((S.finAux_3 h).hTendstoGt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => L2Pt.o, fun _ ℓ => (S.A.pl ℓ).intEqZero, fun x y _ => by simp [valSr.idealNeZero, valSr.finInf_6]⟩
variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}
/-- 由多项式不等式推出该量非负。 -/
theorem eNonneg_3 (hy : S.RepresentsFn y x.1) (hy' : S.RepresentsFn y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendstoFilter
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lamBound_22] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (int i))
    (suppMonomialIff.2 (isIntIff i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
/-- 由线性关系推出乘积的上界。 -/
theorem depthLeE {𝔭 : valSr} (h : 𝔭.SrLam R) {u} (hu : 𝔭 = .inf u) (p : (S.surjIffVal 𝔭).B)
    (hy : S.RepresentsFn y x.1) (hy' : S.RepresentsFn y' z.1)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjIffVal 𝔭).limTop x p + (S.surjIffVal 𝔭).limTop z p - (S.surjIffVal 𝔭).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' heAux => ?_
  have ev := (S.tendstoGtLam_17 h hd he).eventually_lt_const heAux
  subst hu
  have col := (S.infAux_3 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, isIntIff i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩
/-- 分情形证明和式的上界。 -/
theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, valSr.finInf_6, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').LinearIndependentCond_2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real
variable {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (h : ∀ a, (𝔭 a).SrLam R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (p : ∀ a, (S.surjIffVal (𝔭 a)).B)
include h hd
/-- 由线性关系推出和式的上界。 -/
theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBddGtFm a₀) (hz : z ∈ S.isBddGtFm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)) ≤
      S.D x + S.D z - S.D ((APF.Ultralimits.MetricCone.box (x) (z))) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := inlCondEqSupportMonomial_2 hx hc
  obtain ⟨y', hy', ht', isIntIff⟩ := inlCondEqSupportMonomial_2 hz hc
  have hw : S.RepresentsFn (fun i => (APF.RMA.box (y i) (y' i))) ((APF.Ultralimits.MetricCone.box (x) (z))).1 := (hy.box hy').1
  choose n intE lim using fun a => S.tendstoGtLog_23 (h a) (p a)
  have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).filterDisjoint
  have hE := disjointSpan.mono fun i hi =>
    S.d.logBound_292 hi (fun a => n a i) (fun a => intE a i) (hy.1.fin i) (hy'.1.fin i) (int i) (isIntIff i)
  have he := ((((IntLog.tendstoBound_3 hy.1).1.add (IntLog.tendstoBound_3 hy'.1).1).sub (IntLog.tendstoBound_3 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sumLeFinInf hd _ (eNonneg_3 hy hy' (Nat.le_add_left _ _) int isIntIff hE he)
    fun a u ha => depthLeE (h a) ha (p a) hy hy' int isIntIff hE he
  linarith [S.csInfLeInlCondLe hw]
/-- 由线性关系推出和式的上界。 -/
theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)) ≤
      S.D x + S.D z - S.D ((APF.Ultralimits.MetricCone.box (x) (z))) := by
  have box : Tendsto (fun A => (APF.Ultralimits.MetricCone.box (S.truncate A x) (S.truncate A z))) atTop (𝓝 ((APF.Ultralimits.MetricCone.box (x) (z)))) :=
    (MetricCone.contGt.tendsto (x, z)).comp (f := fun A => (S.truncate A x, S.truncate A z))
      ((S.tendstoGtAtTop_11 x).prodMk_nhds (S.tendstoGtAtTop_11 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 x) (tendsto_const_nhds (x := p a))).add
      ((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.bGt (h a)).tendstoGtLam_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuousAux _ r hr)] with A hA
  linarith [depthLeAdd_2 h hd p (mulMembership_8 A x) (mulMembership_8 A z), S.repLeastLe A x, S.repLeastLe A z]
end IndepH
end Ultralimits
end APF
end
end

/- P.M35792 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由线性关系推出和式的上界。 -/
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, (S.surjIffVal (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SrLam R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop z (p a)) ≤
      -S.D ((APF.Ultralimits.MetricCone.box (x) (z))) + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
/-- 由mem推出乘积的上界。 -/
theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν y) ≤ e) :
    dist ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))
/-- 整理多项式得Tendsto。 -/
private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring
/-- 由mono推出幂非负。 -/
private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)
/-- 沿滤子验证所需的f存在。 -/
private theorem tendstoBound_26 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) (hy' : S.RepresentsFn y' x'.1) (hw' : S.RepresentsFn w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (dist x x' * radius z + radius x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvP4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvAux.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvAux.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_2 _ _ _ _ _) hi
/-- 沿滤子验证所需的f存在。 -/
private theorem tendstoBound_29 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (radius x * radius z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvAux.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_4 _ _ _) hi
/-- 沿滤子验证Tendsto。 -/
private theorem tendstoGtMvPoly_4 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux hy hw
  refine tendstoTendstoGt R.U (C := (valSr.fin v).depth R * (radius x * radius z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le
/-- 化简后证明Tendsto。 -/
theorem tendstoGtMvPoly_2 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPoly v x z)) := by
  have lim := S.tendstoGtMvPoly_4 hvAux h h'
  have hTendstoGtSub := S.tendstoGtMvPoly_4 hvAux (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨f, hf, le⟩ := S.tendstoBound_26 hvAux h h' (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨g, hg, le'⟩ := S.tendstoBound_26 hvAux (S.inlCondRep x) (S.inlCondRep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hTendstoGtSub) hf le
  have low := le_of_tendsto_of_tendsto (hTendstoGtSub.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))
/-- 沿滤子验证S.tendstoGtMvPoly恒等式。 -/
private theorem valRingEq_32 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (y z : S.X) :
    S.tendstoGtMvPoly u y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finAux_3 hu).inlCond_2 z _ (S.inlCondRep z)
  rw [e]
  refine subEqZeroAbsNonposIffGt ((S.tendstoGtLam_14 hu ((S.finAux_3 hu).hTendstoGt y _ _ (S.inlCondRep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi
  rw [AGG.mvPEqSum2 (Int.natCast_ne_zero.2 h0) _ _ (valEqZero7 (u i)) fun ℓ hℓ =>
    primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [AGG.logInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
/-- 沿滤子验证S.tendstoGtMvPoly恒等式。 -/
theorem valRingEq_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valSr.fin u).SrLam R)
    (hd : (valSr.fin v').depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPoly v y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, opTgt, -⟩ := (S.inlCondRep z).smul (r : ℝ≥0)
  have lim := S.tendstoGtMvPoly_2 hu.2.1 (z := (r : ℝ≥0) • z) (S.inlCondRep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (opTgt i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hvAux.filterGtLog.1
  have err := (S.tendstoGtLog_30 depth (S.inlCondRep y).tendstoGtLam_23 (S.inlCondRep z).tendstoGtLam_23).add
    (S.tendstoGtLog_30 hu.tendstoGtLog (S.inlCondRep y).tendstoGtLam_23 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.valRingEq_32 hu]
  refine subEqZeroAbsNonposIffGt (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.lamNonneg_5, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (AGG.mvPolyLog_2 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
/-- 改写后证明S.tendstoGtMvPoly为零。 -/
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valSr.fin v).depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux (S.inlCondRep y) (S.inlCondRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
/-- 由lim推出差的上界。 -/
theorem subLeValRing (v) (y z y' z' : S.X) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z - S.tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * radius z + radius y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvAux (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep y') (S.inlCondRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y) (S.inlCondRep z)).sub
    (S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y') (S.inlCondRep z'))) lim le
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]
/-- 由线性关系推出valSr.inf等条件同时成立。 -/
theorem valRingEqOne : (valSr.inf (u₀ R)).SrLam R ∧ (valSr.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendstoFilter.eventually_ge_atTop 1
  have depth : (valSr.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendstoFilter (a := 1)).const_add 1
    refine UFTopUnif.limsupReal (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (logBound_481 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := logBound_481 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (logBound_481 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
  exact (logBound_481 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))
variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExp2 (coeffEqSupp c))
include hac hc
omit hc in
/-- 由one_le_div推出商的上界。 -/
private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
/-- 由线性关系推出Tendsto等条件同时成立。 -/
private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) := by
    refine UFTopUnif.tendstoFilter_2 (C := R.logLeRk2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩
/-- 由线性关系推出Tendsto。 -/
private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infAux_3 hu).logBd16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJA⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal) valRingEqOne.1
    (by rw [valRingEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valRingEqOne.2, one_mul] at lim
/-- 由S.bGt推出S.infLog恒等式。 -/
theorem valRingEq_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R) :
    S.infLog a c y z = (valSr.inf u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.bGt valRingEqOne.1).tendstoGtAtTop_24 _ y z)
    ((((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := inlCondEqSupportMonomial_2 (mulMembership_8 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, isIntIff⟩ := inlCondEqSupportMonomial_2 (mulMembership_8 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (isIntIff i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendstoGtLam_13 hac hc hu hξ hw hw' hρ) (S.tendstoGtLam_15 hac hc hw hw' hρ)
end IndepH
end APF.Ultralimits
end
end
