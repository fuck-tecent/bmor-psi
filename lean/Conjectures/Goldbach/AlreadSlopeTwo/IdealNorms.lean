import Conjectures.Goldbach.AlreadSlopeTwo.OrbitSplitting
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits
import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 -/

section -- P.M94441
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 要求满足 LocMes (Z ∘ e) (z ∘ e) π。 -/ def SubmodCond_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ e : τ ↪ σ, LocMes (Z ∘ e) (z ∘ e) π
/-- 要求满足 Sized (Z α) (z α) π。 -/ def SubmodSizedCond_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ α, Sized (Z α) (z α) π
/-- 要求满足 LocMes (submodAux_21 g Z) z π。 -/ def SubmodSubgroupEquivCond_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ g : sgEquiv, LocMes (submodAux_21 g Z) z π
/-- 要求满足 LocMes Z' z (π + π')。 -/ def SubmodLocCond_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → (∀ α, Loc (Z' α)) → saMvP Z Z' π' → LocMes Z' z (π + π')
/-- 规定ℤ所需满足的全称条件。 -/ def SubmodCond_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, saMvP (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π
/-- 要求以 π 为上界。 -/ def SubmodSizedCond_2 : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π → eventProb (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodDependsOnCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ, (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMes (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))
/-- 用存在条件刻画与sm16有关的性质。 -/ def SubmodDisjointCond : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MAI) (w : τ → ℝ),
  ∃ (V : τ → sm16) (I' : Finset MAI), Disjoint I I' ∧ DependsMes V w I'
/-- 用存在条件刻画与指数函数有关的性质。 -/ def SubmodDisjointCond_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → sm16) (w N : τ → ℝ) (I I' : Finset MAI),
  DependsMes V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MAI)) → (∀ α, DependsOn (Z α) (I : Set MAI)) →
  LocMes Z z π → (∀ β, 0 ≤ N β) → eventProb (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMes (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))
/-- 规定 castGtNeSec (Sum.elim Z V) 的等价表达式。 -/
def SubmodDisjointCond_4 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → sm16) (V V' : τ → sm16) (w : τ → ℝ)
  (I I' K K' : Finset MAI), DependsMes V w I' → DependsMes V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set MAI)) →
  (∀ α, DependsOn (Z' α) (K : Set MAI)) → castGtNeSec Z = castGtNeSec Z' → castGtNeSec (Sum.elim Z V) = castGtNeSec (Sum.elim Z' V')
/-- 要求存在 g 使 Renaming g.1 I。 -/ def SubmodDependsOnCond_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (I : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → (∀ α, DependsOn (Z' α) (I : Set MAI)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : sgEquiv, Renaming g.1 I ∧ saMvP (submodAux_21 g Z) Z' π
/-- 要求存在 g 使 saMvP (submodAux_21 g Z) Z' π。 -/ def SubmodLocCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' π
/-- 用存在条件刻画与g有关的性质。 -/ def SubmodSizedCond : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π → 0 ≤ x →
  ∃ g : sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodExpCond : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MesEquiv Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))
/-- 要求存在 E 使 ZMod2 q Z E π。 -/ def NeZeroSubmodCond_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → MesEquiv Z (fun _ => q) π → ∃ E, ZMod2 q Z E π
/-- 用存在条件刻画与模整数环有关的性质。 -/ def NeZeroSubmodCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (I K : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → MesEquiv Z (fun _ => q) π →
  ∃ (E : σ → MSS → ZMod q) (I' : Finset MAI), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set MAI) ∪ I')) ∧ ZMod2 q Z E π
/-- 要求满足 ZMod2 q Z' E (p + π)。 -/
def NeZeroSubmodCond_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → sm16) (E : σ → MSS → ZMod q)
  (p π : ℝ), ZMod2 q Z E p → saMvP Z Z' π → ZMod2 q Z' E (p + π)
/-- 规定模整数环所需满足的全称条件。 -/
def NeZeroSubmodCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ),
  ZMod2 q Z E p → (∀ α, Loc (Z α)) → ∀ g : sgEquiv, ZMod2 q (submodAux_21 g Z) (fun α => moveVar g (E α)) p
/-- 规定模整数环所需满足的全称条件。 -/ def NeZeroSubmodCond_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) (Y : τ → sm16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZMod2 q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) → ZMod2 q Y (fun β ω => Φ (fun α => E α ω) β) p
/-- 规定模整数环所需满足的全称条件。 -/ def NeZeroSubmodCond_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZMod2 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZMod2 q (sm42 Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p
/-- 要求存在 E 使 ZMod2 q Z E p。 -/
def NeZeroSubmodCond_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E' : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZMod2 q (sm42 Z α γ β χ) E' p →
  ∃ E, ZMod2 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω
/-- 限制 ResGeo.H (fun ω => E α ω - E' α ω) 的上界。 -/
def NeZeroSubmodCond_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E E' : σ → MSS → ZMod q)
  (p p' : ℝ), ZMod2 q Z E p → ZMod2 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α, ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q
/-- 要求满足 saMvP Z' Z π。 -/ def SubmodCond_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π → saMvP Z' Z π
/-- 要求满足 saMvP Z Z'' (π + π')。 -/
def ZSubmodCond : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → sm16) (π π' : ℝ), saMvP Z Z' π → saMvP Z' Z'' π' → saMvP Z Z'' (π + π')
/-- 要求满足 ZMod2 q Z E p'。 -/
def NeZeroSubmodCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p p' : ℝ),
  ZMod2 q Z E p → p ≤ p' → ZMod2 q Z E p'
/-- 要求满足 ZMod2 q (Z ∘ e) (E ∘ e) p。 -/ def NeZeroSubmodCond_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ), ZMod2 q Z E p → ∀ e : τ ↪ σ, ZMod2 q (Z ∘ e) (E ∘ e) p
/-- 规定saMvP所需满足的全称条件。 -/ def SubmodSubgroupEquivCond_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ) (g : sgEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → saMvP Z Z' π → saMvP (submodAux_21 g Z) (submodAux_21 g Z') π
/-- 规定 submodAux_21 (g * g') Z 的等价表达式。 -/
def SubgroupEquivSubmodCond_2 : Prop := ∀ {σ : Type} (g g' : sgEquiv) (Z : σ → sm16), submodAux_21 (g * g') Z = submodAux_21 g (submodAux_21 g' Z)
/-- 要求满足 LocMes Z z π'。 -/ def SubmodCond_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ), LocMes Z z π → π ≤ π' → LocMes Z z π'
/-- 规定指数函数所需满足的全称条件。 -/ def SubmodExpCond_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMes (sm42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))
/-- 要求存在 g 使 saMvP (submodAux_21 g Z) Z' (π + π')。 -/ def SubmodSubgroupEquivCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → LocMes Z' z π' → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' (π + π')
/-- 要求 SubmodCond_46 等条件。 -/ def SubmodCondZSubmod : Prop :=
  SubmodCond_46 ∧ SubmodSizedCond_3 ∧ SubmodSubgroupEquivCond_9 ∧ SubmodLocCond_6 ∧ SubmodCond_30 ∧ SubmodSizedCond_2 ∧ SubmodDependsOnCond_2 ∧ SubmodDisjointCond ∧ SubmodDisjointCond_2 ∧ SubmodSubgroupEquivCond_8 ∧ SubgroupEquivSubmodCond_2 ∧
  SubmodDependsOnCond_4 ∧ SubmodLocCond_5 ∧ SubmodSizedCond ∧ SubmodExpCond ∧ NeZeroSubmodCond_6 ∧ NeZeroSubmodCond_12 ∧ NeZeroSubmodCond_4 ∧ NeZeroSubmodCond_7 ∧ NeZeroSubmodCond_8 ∧ NeZeroSubmodCond_5 ∧
  NeZeroSubmodCond_10 ∧ NeZeroSubmodCond_9 ∧ SubmodCond_29 ∧ ZSubmodCond ∧ NeZeroSubmodCond_2 ∧ NeZeroSubmodCond_11 ∧ SubmodCond_55 ∧ SubmodExpCond_3 ∧ SubmodSubgroupEquivCond_5
end Arithmetic.E
end
end

section -- P.M51753
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明 IsProbabilityMeasure (μ.map g)。 -/ theorem isProbabilityMeasureAux_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) : IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
/-- 证明 IsProbabilityMeasure (castGtNeSec Z)。 -/ theorem isProbMeasAux3 {σ : Type} [Fintype σ] {Z : σ → sm16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 (msGt2 l)
/-- 逐步推得条件 SubmodCond_46。 -/ theorem unfoldMeasure : SubmodCond_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := msGt2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => mes4 ((z ∘ e) b)) = (Measure.pi fun α => mes4 (z α)).map (fun x b => x (e b)) := (mes11 (fun α => mes4 (z α)) e).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 逐步推得条件 SubmodSizedCond_3。 -/ theorem unfoldMeasure_2 : SubmodSizedCond_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := msGt2 h.1
  have h1 : prodMes.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : mes4 (z α) = (Measure.pi fun α => mes4 (z α)).map (fun x => x α) := ((measurePreserving_eval (fun α => mes4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写后证明条件 SubmodSubgroupEquivCond_9。 -/ theorem locSubmod : SubmodSubgroupEquivCond_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e : castGtNeSec (submodAux_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2
/-- 用反证法证明条件 SubmodLocCond_6。 -/ theorem locProductSubmods : SubmodLocCond_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbMeasAux3 h.1
  have := isProbMeasAux3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBd17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => mes4 (z α))
  linarith [h.2]
end Arithmetic.E.inrE
end
end

section -- P.M33282
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete
/-- 逐点验证DependsOn的等式。 -/ theorem dependsOnGtUniv {ρ : Type} {Z : ρ → sm16} {I : Finset MAI} (h : ∀ α, DependsOn (Z α) (I : Set MAI)) :
    DependsOn (fun ω α => Z α ω) (I : Set MAI) := by
  intro x y hxy
  exact funext fun α => h α hxy
/-- 求出 prodMes.map (fun ω => (f ω, g ω)) 的等价表达式。 -/ theorem prodEq_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ] [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MSS → Γ} {g : MSS → Δ} {I I' : Finset MAI}
    (hf : DependsOn f (I : Set MAI)) (hg : DependsOn g (I' : Set MAI)) (hd : Disjoint I I') :
    prodMes.map (fun ω => (f ω, g ω)) = (prodMes.map f).prod (prodMes.map g) := (indepFunA (APF.ResGeo.indepA hf hg hd)).map_prod_eq_prod_map_map
    (msA ⟨I, hf⟩).aemeasurable (msA ⟨I', hg⟩).aemeasurable
/-- 利用单调性证明与指数函数有关的存在性结论。 -/
theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ) (PosDefCond FinrankCondition : MSS → τ → ℤ) (w N : τ → ℝ)
    (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) :
    fderivEqAdd (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
             ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have hLocEqSubmodSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (msA hLocEqSubmodSubfield)]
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
  have e : (Measure.pi fun β => mes4 (w β)).map (fun x => x + v.2) = Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β
/-- 逐点验证指数函数的比较关系。 -/
theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ) (PosDefCond FinrankCondition : MSS → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)))
    (hc : fderivEqAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) ≤ π)
    (hUnivGtGood : prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} ≤ π') :
    fderivEqAdd (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i) (Measure.pi fun i => mes4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have liftAux_8 : Loc fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => mes4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCond PosDefCond FinrankCondition w N loc68 natural2 locFinrankCondition hN hind
  have h2 := ciSupLeApplyLe (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) g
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
  have e3A : Measure.pi (fun i => mes4 (Sum.elim z w i)) = ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [hh, hP, ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeApplyLe ((prodMes.map IsIntegralSubgroupCond).prod P) ((Measure.pi fun α => mes4 (z α)).prod P) h
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3A]
  have h5 := addBd17 (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i) (((prodMes.map IsIntegralSubgroupCond).prod P).map h)
    (((Measure.pi fun α => mes4 (z α)).prod P).map h)
  linarith
/-- 逐点验证条件 SubmodDisjointCond_2。 -/ theorem derivationDetLaw : SubmodDisjointCond_2 := by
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
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) = prodMes.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π' ⟨I, der3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolyAux_44⟩ hN hind hc.2 hUnivGtGood
end Arithmetic.E.inrE
end
end

section -- P.M46824
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
namespace SubmodZModCond_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 以 Function.update v α (v α + f v) 定义此量。 -/ def updateAux_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
/-- 以 (x α, fun b => x b) 定义此量。 -/ def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
/-- 根据条件分段定义 zMod41。 -/ def zMod41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ := fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
/-- 以 (c.1 + f (zMod41 α (0, c.2)), c.2) 定义此量。 -/ def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod41 α (0, c.2)), c.2)
/-- 分情况证明 zMod41 α (zMod_72 α x) = x。 -/ theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod41, zMod_72]
  · simp [zMod41, zMod_72, hβ]
/-- 求出 zMod_72 α (updateAux_8 α f x) 的等价表达式。 -/ theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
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
/-- 给出 fderivEqAdd μ ν 的上界。 -/ theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) := isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) := isProbabilityMeasureAux_2 Measurable.of_discrete
  have h := ciSupLeApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h
/-- 改写后证明Measure.pi的不等关系。 -/ theorem measureEq_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => mes4 (z β)).map (zMod_72 α) = (mes4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => mes4 (z β)).map (fun x => x α) = mes4 (z α) := (measurePreserving_eval (fun β => mes4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => mes4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) = Measure.pi fun b : {b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 (fun β => mes4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h
/-- 利用外延性证明与指数函数有关的存在性结论。 -/ theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp
end SubmodZModCond_19
open SubmodZModCond_19
/-- 分情况证明条件 SubmodDependsOnCond_2。 -/ theorem inlInrAbsNonneg : SubmodDependsOnCond_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := msGt2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) = (castGtNeSec Z).map (updateAux_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateAux_8]
    · simp [updateAux_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateAux_8 α f)) := isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) := isProbabilityMeasureAux_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateAux_8 α f)) ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) ≤ π := (ciSupLeApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) (Measure.pi fun β => mes4 (z β)) ≤ 2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)).map (zMod_72 α) = ((Measure.pi fun β => mes4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureEq_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 := measureEqZero_3 _
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α)) (Measure.pi fun b : {b // b ≠ α} => mes4 (z b))
      (fun w x => x + f (zMod41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) := fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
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

section -- P.M48256
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits
/-- 给出 eventProb (fun ω => A ω ∨ B ω) 的上界。 -/ theorem addBound_33 (A B : MSS → Prop) : eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  show prodMes.real {ω | A ω ∨ B ω} ≤ prodMes.real {ω | A ω} + prodMes.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)
/-- 分情况证明条件 NeZeroSubmodCond_4。 -/ theorem zModAddBound : NeZeroSubmodCond_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α, Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩
/-- 逐步推得条件 NeZeroSubmodCond_7。 -/ theorem locZMod_2 : NeZeroSubmodCond_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩
/-- 用反证法证明条件 NeZeroSubmodCond_8。 -/ theorem zModCongrF : NeZeroSubmodCond_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs), ?_⟩
  refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) := funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)
/-- 分情况证明条件 NeZeroSubmodCond_5。 -/ theorem polynomialZMod_2 : NeZeroSubmodCond_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) = fun δ => (sm42 Z α γ β χ δ ω : ZMod q) := by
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
/-- 分情况证明条件 NeZeroSubmodCond_10。 -/ theorem hbExistsRightInv_2 : NeZeroSubmodCond_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q))) (fun δ => (sm42 Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := by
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
/-- 逐点验证条件 NeZeroSubmodCond_11。 -/ theorem zModAddMonoidHom_3 : NeZeroSubmodCond_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl
end Arithmetic.E.inrE
end
end

section -- P.M22894
open MeasureTheory
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 逐步推得条件 SubmodCond_55。 -/ theorem submodCond_36 : SubmodCond_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩
/-- 改写后证明条件 SubmodExpCond_3。 -/ theorem keyMemComplSingletonIff_2 (haddAux : SubmodDependsOnCond_2) : SubmodExpCond_3 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := haddAux Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _))
  have e1 : sm42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β => Z β ω := by
    simp [sm42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) = π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key
/-- 由 σ 推出 SubgroupEquivSubmodCond_2。 -/ theorem arithmeticAux_260 : SubgroupEquivSubmodCond_2 := by
  intro σ g g' Z
  rfl
/-- 由 h1 推出 SubmodCondZSubmod。 -/
theorem arithmeticSubmodCond (h1 : SubmodCond_46) (h2 : SubmodSizedCond_3) (h3 : SubmodSubgroupEquivCond_9) (h4 : SubmodLocCond_6) (h5 : SubmodCond_30) (h6Aux : SubmodSizedCond_2)
    (h7 : SubmodDependsOnCond_2) (h8Aux : SubmodDisjointCond) (h9Aux : SubmodDisjointCond_2) (h10Aux : SubmodSubgroupEquivCond_8) (h11Aux : SubmodDependsOnCond_4) (h12 : SubmodLocCond_5)
    (h13 : SubmodSizedCond) (depH6 : SubmodExpCond) (dep131 : NeZeroSubmodCond_6) (exp148 : NeZeroSubmodCond_12) (dep132 : NeZeroSubmodCond_4) (memComplSingletonIff_4 : NeZeroSubmodCond_7)
    (memComplSingletonIff_6 : NeZeroSubmodCond_8) (memComplSingletonIff : NeZeroSubmodCond_5) (h21 : NeZeroSubmodCond_10) (memComplSingletonIff_2 : NeZeroSubmodCond_9) (h23 : SubmodCond_29) (zModCastHom_3 : ZSubmodCond) (memComplSingletonIff_5 : NeZeroSubmodCond_2)
    (memComplSingletonIff_7 : NeZeroSubmodCond_11) (memComplSingletonIff_3 : SubmodSubgroupEquivCond_5) : SubmodCondZSubmod :=
  ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, arithmeticAux_260, h11Aux, h12, h13, depH6, dep131, exp148, dep132, memComplSingletonIff_4, memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submodCond_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩
end Arithmetic.E
end
end

section -- P.M27668
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete Arithmetic.E
/-- 逐步推得条件 NeZeroSubmodCond_6。 -/ theorem arithmeticElimInr_3 : NeZeroSubmodCond_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := APF.Ultralimits.IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩
/-- 逐点验证条件 NeZeroSubmodCond_12。 -/ theorem zModDependsOn : NeZeroSubmodCond_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := APF.ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOnEq_3 : DependsOn E₀ ((I ∪ J : Finset MAI) : Set MAI) := (APF.ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MAI) : Set MAI) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) := (APF.ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := dist12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := APF.ResGeo.renamingBd hDependsOnEq_3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val : ℤ))
        (prodMes.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete, map_measureReal_apply (msA mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := APF.ResGeo.ExpDep.dependsOn5 hg hDependsOnEq_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J, Finset.disjoint_left.2 fun a ha haJ => Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α, dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩
end Arithmetic.E.inrE
end
end

section -- P.M05779
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
open Classical in
/-- 分情况证明prodMes.map的等式。 -/ theorem measureEq_28 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : MSS → ∀ β, ArHeights6.box (w β)}
    (hE : APF.ResGeo.LocU E) : prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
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
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
open Classical in
/-- 由 τ 推出 SubmodDisjointCond。 -/ theorem boxMeasureEq : SubmodDisjointCond := by
  intro τ _ I w
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := APF.ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureEq_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArHeights6.box (w β)) : ℤ)) (hDepPos_3 h)
end Arithmetic.E.inrE
end
end

section -- P.M67283
open MeasureTheory
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明条件 NeZeroSubmodCond_9。 -/ theorem hELoc : NeZeroSubmodCond_9 := by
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
    calc r ≤ ResGeo.prodMes.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) := measureReal_mono hsub
      _ ≤ ResGeo.eventProb (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) + ResGeo.eventProb (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submodDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diffExp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diffExp
  linarith
end Arithmetic.E.inrE
end
end

section -- P.M48325
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明条件 SubmodCond_30。 -/ theorem unfoldLeTrans : SubmodCond_30 := by
  intro σ τ _ Z Z' π h f
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))
/-- 逐步推得条件 SubmodSizedCond_2。 -/ theorem keyMeasure : SubmodSizedCond_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBd (prodMes.map X) (mes4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete, measureReal_def (mes4 _), ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht
/-- 由 σ 推出 SubmodCond_29。 -/ theorem unfoldLeTrans_2 : SubmodCond_29 := by
  intro σ _ Z Z' π h
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩
/-- 分情况证明条件 ZSubmodCond。 -/ theorem zUnfold : ZSubmodCond := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold saMvP at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}
/-- 逐步推得条件 NeZeroSubmodCond_2。 -/ theorem arithmeticElimInr_2 : NeZeroSubmodCond_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩
end Arithmetic.E.inrE
end
end

section -- P.M85853
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用toEquiv定义 submodAux_313。 -/ def submodAux_313 (g : sgEquiv) : MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g
/-- 改写后证明条件 SubmodSubgroupEquivCond_8。 -/ theorem submodReal : SubmodSubgroupEquivCond_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : prodMes.map (submodAux_313 g) = prodMes := mesEqInfPiEq g⁻¹
  have hs : {ω | ∃ α, submodAux_21 g Z α ω ≠ submodAux_21 g Z' α ω} = (submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : prodMes.real ((submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = prodMes.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submodAux_313 g).map_apply, hP]
  unfold saMvP eventProb at h ⊢
  rw [hs, he]
  exact h
end Arithmetic.E.inrE
end
end

section -- P.M77414
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 分情况证明条件 SubmodExpCond。 -/ theorem unfoldHQ : SubmodExpCond := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MesEquiv
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α : ℤ)) hQ' (Measure.pi fun α => mes4 (z α))).trans ?_
  refine add_le_add ht ((measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)
end Arithmetic.E.inrE
end
end

section -- P.M57678
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明moveVar的等价条件。 -/ private theorem locIffSubmod {σ : Type} (g : sgEquiv) (Z Z' : σ → sm16) (ω : MSS) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submodAux_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl
/-- 利用外延性证明 saMvP (submodAux_21 g Z) Z' π。 -/ private theorem submodAux_483 {σ : Type} [Fintype σ] (g : sgEquiv) (Z Z' : σ → sm16) (π : ℝ)
    (h : prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : saMvP (submodAux_21 g Z) Z' π := by
  unfold saMvP eventProb
  have e : {ω | ∃ α, submodAux_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} := Set.ext fun ω => (locIffSubmod g Z Z' ω).symm
  rw [e]
  exact h
/-- 逐点验证条件 SubmodDependsOnCond_4。 -/ theorem hZDependsOn : SubmodDependsOnCond_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZ' α e
  have m := msA (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := msA (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete, map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submodAux_483 g Z Z' π hoff⟩
/-- 逐步推得条件 SubmodLocCond_5。 -/ theorem hZLoc_2 : SubmodLocCond_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, submodAux_483 g Z Z' π (hg.trans hπ)⟩
/-- 逐步推得条件 SubmodSubgroupEquivCond_5。 -/ theorem hZLoc : SubmodSubgroupEquivCond_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := msA (ResGeo.Loc.prodSubms hZImpl.1)
  have m' := msA (ResGeo.Loc.prodSubms hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBd17 (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absMesEq (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht
/-- 逐步推得条件 SubmodSizedCond。 -/ theorem analyticAtLoc_2 : SubmodSizedCond := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  have m0 := msA analyticAtA
  have gMemIdeal := msA hX.1
  haveI : IsProbabilityMeasure (prodMes.map (ResGeo.sm60 x 0)) := isProbabilityMeasureAux_2 m0
  haveI : IsProbabilityMeasure (prodMes.map X) := isProbabilityMeasureAux_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (prodMes.map (ResGeo.sm60 x 0)) (prodMes.map X) ≤ π := by
    refine (addBd17 _ (mes4 x) _).trans ?_
    rw [absMesEq (mes4 x) (prodMes.map X)]
    linarith [BddDeg.mesNonpos hx, hX.2]
  exact hg.trans ht
end Arithmetic.E.inrE
end
end

section -- P.M77512
namespace Arithmetic.E
/-- 由 arithmeticSubmodCond 推出 SubmodCondZSubmod。 -/ theorem arithmeticElimInr : SubmodCondZSubmod :=
  arithmeticSubmodCond Arithmetic.E.inrE.unfoldMeasure
    Arithmetic.E.inrE.unfoldMeasure_2
    Arithmetic.E.inrE.locSubmod
    Arithmetic.E.inrE.locProductSubmods
    Arithmetic.E.inrE.unfoldLeTrans
    Arithmetic.E.inrE.keyMeasure
    Arithmetic.E.inrE.inlInrAbsNonneg
    Arithmetic.E.inrE.boxMeasureEq
    Arithmetic.E.inrE.derivationDetLaw
    Arithmetic.E.inrE.submodReal
    Arithmetic.E.inrE.hZDependsOn
    Arithmetic.E.inrE.hZLoc_2
    Arithmetic.E.inrE.analyticAtLoc_2
    Arithmetic.E.inrE.unfoldHQ
    Arithmetic.E.inrE.arithmeticElimInr_3
    Arithmetic.E.inrE.zModDependsOn
    Arithmetic.E.inrE.zModAddBound
    Arithmetic.E.inrE.locZMod_2
    Arithmetic.E.inrE.zModCongrF
    Arithmetic.E.inrE.polynomialZMod_2
    Arithmetic.E.inrE.hbExistsRightInv_2
    Arithmetic.E.inrE.hELoc
    Arithmetic.E.inrE.unfoldLeTrans_2
    Arithmetic.E.inrE.zUnfold
    Arithmetic.E.inrE.arithmeticElimInr_2
    Arithmetic.E.inrE.zModAddMonoidHom_3
    Arithmetic.E.inrE.hZLoc
end Arithmetic.E
end

section -- P.M85888
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用对数定义 logNorm。 -/ def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|
/-- 用绝对范数定义 uniqueFactorMonoidAux。 -/ def uniqueFactorMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)
/-- 以 4 * X / (1 + X) ^ 2 定义此量。 -/ def maxLeRange {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
/-- 以 4 * z / (1 + z) ^ 2 定义此量。 -/ def mvPolyChart (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2
/-- 以 100 * (d + 1) ^ 3 定义此量。 -/ def arithmeticAbelianHeights_7 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
/-- 用乘方定义 arithmeticAux_18。 -/ def arithmeticAux_18 (d r : ℕ) : ℕ := 100 * (arithmeticAbelianHeights_7 d + (d + 1) * r ^ 4)
/-- 要求 1 ≤ logDiscr F。 -/ def NumFieldLogDiscrCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F
/-- 规定维数所需满足的全称条件。 -/ def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x) ∧ (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|
/-- 要求存在 u 使 u ≠ 0。 -/ def NumFieldIdealCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w
/-- 规定绝对范数所需满足的全称条件。 -/ def NumFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))
/-- 要求存在满足绝对范数条件的 a、c。 -/ def NumFieldInfinitePlaceCond_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    varLocalHeight c ≤ AbcStatement.ht X + logDiscr F ∧ varLocalHeight a ≤ AbcStatement.ht X + logDiscr F + B ∧ varLocalHeight (c - a) ≤ AbcStatement.ht X + logDiscr F + B + 1 ∧
    finrank ℚ F * (AbcStatement.ht X - B) ≤ logNorm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * logDiscr F
/-- 规定绝对范数所需满足的全称条件。 -/ def CastRingHomSeparableCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  uniqueFactorMonoidAux (Ideal.span {a}) + uniqueFactorMonoidAux (Ideal.span {c - a}) + uniqueFactorMonoidAux (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)
/-- 要求 Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I 等条件。 -/
def PrimePowerGroupingBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧ (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)
/-- 要求存在满足维数条件的 u。 -/ def ArH : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - uniqueFactorMonoidAux (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))
/-- 要求存在满足维数条件的 ζ、α。 -/ def NumFieldLogCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧ varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F
/-- 要求存在满足绝对范数条件的 s、t。 -/ def NumFieldLogCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F ∧
    varLocalHeight s ≤ finrank ℚ F * varLocalHeight c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
/-- 规定对数所需满足的全称条件。 -/ def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y
/-- 规定和所需满足的全称条件。 -/ def NumFieldAbcStatementCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (maxLeRange X) ∧ AbcStatement.ht (maxLeRange X) ≤ 2 * AbcStatement.ht X + 5
/-- 规定和所需满足的全称条件。 -/ def NumFieldAbcStatementCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement.logarithmicRadical (maxLeRange X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2
/-- 限制 ‖mvPolyChart^[j] z‖ 的上界。 -/ def ArithCond_161 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖mvPolyChart^[i] z‖ →
  ‖mvPolyChart^[j] z‖ ≤ (2 : ℝ) * 16 ^ d
/-- 要求存在 X 使 X ≠ 0。 -/ def BddDegA : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → 5 ≤ AbcStatement.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧ AbcStatement.ht x ≤ AbcStatement.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X
/-- 用存在条件刻画与维数有关的性质。 -/ def RedData : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  ∃ z : LtA r → 𝓞 F, RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticAux_18 (finrank ℚ F) r * logDiscr F) z
/-- 要求满足 NumFieldAbcStatementCond_8。 -/ def BddDegreeCond_14 : Prop := NumMap → NumFieldAbcStatementCond_8
/-- 要求满足 BddDegA。 -/ def BddDegreeCond_4 : Prop := NumFieldAbcStatementCond_8 → NumFieldAbcStatementCond_3 → ArithCond_161 → BddDegA
/-- 要求满足 NumFieldInfinitePlaceCond_25。 -/
def ArithCondCond_43 : Prop := NumFieldIdealCond_8 → NumFieldFinrankCond_62 → MaxDerivationCond → NumFieldInfinitePlaceCond_25
/-- 要求满足 ArH。 -/ def ArithCondCond_4 : Prop := PrimePowerGroupingBound → NumFieldIdealCond_8 → MaxDerivationCond → ArH
/-- 要求满足 NumFieldLogCond_30。 -/ def ArithCond_272 : Prop := NumFieldIdealCond_8 → MaxDerivationCond → NumFieldLogCond_30
end Arithmetic.F
end
end

section -- P.M83255
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 将 a、c 等组织成一组数据。 -/ structure NumFieldMvPolyRelInfinite (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  arithmeticActionDistBound : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  submodAux_54 : Fin (r ^ 2 + 1) → 𝓞 F
  sumLeMul : ℤ
  nb : ℤ
  notBallCountable : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  mulBd : ℤ
  constantCoeffEqAdd : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  singleIdentity : (sumLeMul : 𝓞 F) * a = (∏ j, arithmeticActionDistBound j ^ ex r j) * a₂
  evalIdentity : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  polynomialEqMvPolynomial : (notBallCountable : 𝓞 F) * c = (∏ j, submodAux_54 j ^ ex r j) * c₂
  eα : ζ * α = mulBd
  eβ : ξ * β = constantCoeffEqAdd
  mulBoundAux_3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : sumLeMul ≠ 0 ∧ nb ≠ 0 ∧ notBallCountable ≠ 0 ∧ mulBd ≠ 0 ∧ constantCoeffEqAdd ≠ 0 ∧ M₀ ≠ 0
namespace NumFieldMvPolyRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
/-- 用乘方定义 M₁。 -/ def M₁ : ℤ := R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable
/-- 以 R.M₀ * R.M₁ 定义此量。 -/ def μ : ℤ := R.M₀ * R.M₁
/-- 用连乘积定义 U。 -/ def U : 𝓞 F := ∏ j, R.arithmeticActionDistBound j ^ ex r j
/-- 以 ∏ j, R.ub j ^ ex r j 定义此量。 -/ def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
/-- 以 ∏ j, R.submodAux_54 j ^ ex r j 定义此量。 -/ def W : 𝓞 F := ∏ j, R.submodAux_54 j ^ ex r j
/-- 用乘方定义 a₁。 -/ def a₁ : 𝓞 F := R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂
/-- 用乘方定义 b₁。 -/ def b₁ : 𝓞 F := R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂
/-- 用乘方定义 c₁。 -/ def c₁ : 𝓞 F := (R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.c₂
/-- 以 (R.s₀ + R.t₀) * R.a₁ 定义此量。 -/ def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
/-- 以 R.t₀ * R.b₁ 定义此量。 -/ def t' : 𝓞 F := R.t₀ * R.b₁
/-- 用连乘积定义 φ。 -/ def φ : 𝓞 F := (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submodAux_54 j ^ (ex r j - 1))
end NumFieldMvPolyRelInfinite
/-- 用LtA定义 totalDegreeMul。 -/ def totalDegreeMul {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r) : LtA r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c, (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.arithmeticActionDistBound, R.ub, R.submodAux_54] vj.1 vj.2
/-- 规定维数所需满足的全称条件。 -/ def LogFinrankCond_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - uniqueFactorMonoidAux (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))
/-- 记录与维数有关的约束。 -/ def LogFinrankCond_3 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧ varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧
    varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F
/-- 将 hX、ha 等组织成一组数据。 -/
structure NumFieldAbcStatementLogDiscrData {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  toAffPt : varLocalHeight R.c ≤ AbcStatement.ht X + logDiscr F
  boundedDegreePolynomial : varLocalHeight R.a ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)
  bbA : varLocalHeight (R.c - R.a) ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1
  notBallCountable : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * logDiscr F
  idealMem : uniqueFactorMonoidAux (Ideal.span {R.a}) + uniqueFactorMonoidAux (Ideal.span {R.c - R.a}) + uniqueFactorMonoidAux (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F * logDiscr F)
  mulBd : LogFinrankCond_2 r R.arithmeticActionDistBound R.sumLeMul R.a
  constantCoeffEqAdd : LogFinrankCond_2 r R.ub R.nb (R.c - R.a)
  sc : LogFinrankCond_2 r R.submodAux_54 R.notBallCountable R.c
  mulBoundAux_39 : LogFinrankCond_3 r R.ζ R.α R.mulBd R.a
  finrankAux_3 : LogFinrankCond_3 r R.ξ R.β R.constantCoeffEqAdd (R.c - R.a)
  hLogBound_16 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
  hFinrankBound : varLocalHeight R.s₀ ≤ finrank ℚ F * varLocalHeight R.c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
/-- 要求存在 R 使 NumFieldAbcStatementLogDiscrData R X。 -/
def NumFieldMvPolyCond_82 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : NumFieldMvPolyRelInfinite F r, NumFieldAbcStatementLogDiscrData R X
/-- 要求 aeval (totalDegreeMul R) (rel r i) = 0。 -/
def NumFieldMvPolyCond_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : NumFieldMvPolyRelInfinite F r) (i : Fin 7),
  aeval (totalDegreeMul R) (rel r i) = 0
/-- 规定维数所需满足的全称条件。 -/
def NumFieldAbcStatementCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticAux_18 (finrank ℚ F) r * logDiscr F) (totalDegreeMul R)
/-- 规定维数所需满足的全称条件。 -/ def NumFieldFinrankCond_237 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  (∀ x, varLocalHeight (totalDegreeMul R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
  (∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), varLocalHeight (totalDegreeMul R x) ≤ AbcStatement.ht X + arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ∧
  (varLocalHeight (totalDegreeMul R LtA.coeffGt) ≤ AbcStatement.ht X / r + arithmeticAux_18 (finrank ℚ F) r * logDiscr F ∧
    varLocalHeight (totalDegreeMul R LtA.equivPerm_2) ≤ AbcStatement.ht X / r + arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ∧
  varLocalHeight (totalDegreeMul R LtA.m) ≤ arithmeticAux_18 (finrank ℚ F) r * logDiscr F
/-- 要求 totalDegreeMul R LtA.c ≠ 0 等条件。 -/
def NumFieldAbcStatementCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X → totalDegreeMul R LtA.c ≠ 0 ∧ totalDegreeMul R LtA.m ≠ 0 ∧
  finrank ℚ F * (AbcStatement.ht X - arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.c)) ∧
  finrank ℚ F * (varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtA.b0A) + AbcStatement.ht X * (δ - 6 / r) - arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ≤
    intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ∧ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ≤ 10 * finrank ℚ F * AbcStatement.ht X
/-- 要求满足 NumFieldMvPolyCond_82。 -/
def ArithCondCond_31 : Prop := NumFieldInfinitePlaceCond_25 → CastRingHomSeparableCond_2 → ArH → NumFieldLogCond_30 → NumFieldLogCond_8 → NumFieldMvPolyCond_82
/-- 要求满足 NumFieldFinrankCond_237。 -/ def FinrankCond_9 : Prop := MaxDerivationCond → NumFieldFinrankCond_237
/-- 要求满足 NumFieldAbcStatementCond_5。 -/ def FinrankCond_11 : Prop := MaxDerivationCond → NumFieldAbcStatementCond_5
end Arithmetic.F
end
end

section -- P.M17388
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
/-- 改写后证明 ‖φ x‖ ≤ house x。 -/ lemma normLeHouse_7 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ
/-- 改写后证明 house x ≤ X。 -/ lemma houseLeX {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
/-- 改写后证明 w x ≤ house x。 -/ lemma houseBound_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact normLeHouse_7 _ x
/-- 给出 mixedEmbedding.minkowskiBound F 1 的上界。 -/ lemma mixedEmbeddingLeNNReal (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤ ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _
/-- 构造满足判别式条件的 θ。 -/ lemma intermediateFieldEqHouse (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧ house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have integerAux_17 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) := lt_of_le_of_lt (mixedEmbeddingLeNNReal F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧ ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := houseLeX (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [integerAux_17] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)
/-- 选取 pb 使 pb.gen = θ。 -/ lemma genEq_12 {F : Type} [Field F] [NumberField F] (θ : F) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    ∃ pb : PowerBasis ℚ F, pb.gen = θ := by
  refine ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), ?_⟩
  simp
/-- 选取 n 使 (n : ℚ) = Algebra.discr ℚ pb.basis。 -/ lemma discrEq_2 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) := Algebra.discr_isIntegral ℚ (fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩
/-- 给出 |(n : ℝ)| 的上界。 -/ lemma dimBound_5 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (n : ℤ)
    (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H) (hh : house pb.gen ≤ H) :
    |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  rw [← hn] at h
  rw [map_intCast] at h
  have hn' : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
  have hb : ∀ i j : Fin pb.dim, ‖(e j) pb.gen - (e i) pb.gen‖ ≤ 2 * H := by
    intro i j
    have h1 : ‖(e j) pb.gen‖ ≤ H := (normLeHouse_7 (e j).toRingHom pb.gen).trans hh
    have h2 : ‖(e i) pb.gen‖ ≤ H := (normLeHouse_7 (e i).toRingHom pb.gen).trans hh
    calc _ ≤ ‖(e j) pb.gen‖ + ‖(e i) pb.gen‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith
  have hC : (1 : ℝ) ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  have key : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → ℝ) (C : ℝ), (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ C) → ∏ j ∈ s, f j ≤ C ^ s.card := by
    intro s f C h0 h1
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ h0 h1
  rw [← hn', h, norm_prod]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ (((2 * H) ^ 2) ^ pb.dim) ^ (Finset.univ : Finset (Fin pb.dim)).card := by
        refine key _ _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        refine (key _ _ ((2 * H) ^ 2) (fun _ _ => norm_nonneg _) fun j _ => ?_).trans ?_
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
        · exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
/-- 给出 house (∑ i ∈ s, f i) 的上界。 -/ lemma houseBound_19 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → F) :
    house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 给出 house ((m : F) * y ^ k) 的上界。 -/ lemma houseLeMax {F : Type} [Field F] [NumberField F] (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  calc house ((m : F) * y ^ k) ≤ house (m : F) * house (y ^ k) := house_mul_le _ _
    _ ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
        rw [house_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left ((house_pow y k).le.trans
          (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)) (abs_nonneg _)
/-- 以 max 1 (house (c : F)) ^ finrank ℚ F 为上界。 -/ lemma idealLeMax {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ c : ℤ) : ℚ)) = Algebra.norm ℚ (c : F) := by
    exact Algebra.coe_norm_int c
  have h2 := InfinitePlace.prod_eq_abs_norm (c : F)
  have h3 : |((Algebra.norm ℤ c : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (c : F) ^ w.mult := by
    rw [h2, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (by positivity) ((houseBound_2 w _).trans (le_max_right _ _)) _
/-- 选取 s、w 使 (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w。 -/ lemma mulEqHouse {F : Type} [Field F] [NumberField F] (θ : 𝓞 F) (pb : PowerBasis ℚ F)
    (hpb : pb.gen = θ) (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ)
    (hν : 0 < ν) : ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧ house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hIsIntegralEqPoly_2 : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (R := ℤ) (B := pb) (hpb ▸ hIsIntegralEqPoly_2)
    x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hmem
  have hmonAux : (minpoly ℤ (θ : F)).Monic := minpoly.monic hIsIntegralEqPoly_2
  set q := Polynomial.modByMonic p (minpoly ℤ (θ : F)) with hq
  have hq1Aux : Polynomial.aeval (θ : F) q = Polynomial.aeval (θ : F) p := Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _)
  have hdegAux : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p hmonAux (minpoly.ne_one ℤ _)).trans_le ?_
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIsIntegralEqPoly_2
    have h2 : (minpoly ℚ (θ : F)).natDegree = (minpoly ℤ (θ : F)).natDegree := by
      rw [h1, hmonAux.natDegree_map]
    rw [← h2]
    exact minpoly.natDegree_le _
  have hq2Aux : ((Polynomial.aeval θ q : 𝓞 F) : F) = (((n : 𝓞 F) * x : 𝓞 F) : F) := by
    have h4 : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q := (Polynomial.aeval_algebraMap_apply F θ q).symm
    rw [h4, hq1Aux, hp, Algebra.smul_def, ← hn, map_intCast]
    push_cast
    rfl
  have hq3 : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    exact RingOfIntegers.ext hq2Aux
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i, ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq3, Polynomial.aeval_eq_sum_range' hdegAux, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    have hdivAux : q.coeff i % ν + ν * (q.coeff i / ν) = q.coeff i := by
      linarith [Int.mul_ediv_add_emod (q.coeff i) ν]
    conv_lhs => rw [← hdivAux]
    push_cast
    ring
  · have hs : (((∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i : 𝓞 F)) : F) =
        ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : F) * (θ : F) ^ i := by
      push_cast
      rfl
    rw [hs]
    refine (houseBound_19 _ _).trans ?_
    have hCoeffEqZero : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F := by
          refine Finset.sum_le_sum fun i hi => (houseLeMax _ _ _).trans ?_
          have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
          have h1 : q.coeff i % ν < ν := Int.emod_lt_of_pos _ hν
          have h5 : |((q.coeff i % ν : ℤ) : ℝ)| ≤ ν := by
            rw [abs_of_nonneg (by exact_mod_cast h0)]
            exact_mod_cast h1.le
          exact mul_le_mul h5 (pow_le_pow_right₀ hCoeffEqZero (Finset.mem_range.1 hi).le)
            (pow_nonneg (zero_le_one.trans hCoeffEqZero) _) (by exact_mod_cast hν.le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
/-- 逐步推得条件 NumFieldLogCond_8。 -/ theorem norm2 : NumFieldLogCond_8 := by
  intro F _ _ a c hc
  obtain ⟨θ, hθ, logHeightAux_14⟩ := intermediateFieldEqHouse F
  obtain ⟨pb, hpb⟩ := genEq_12 (θ : F) hθ
  obtain ⟨n, hn⟩ := discrEq_2 pb (hpb ▸ θ.isIntegral_coe)
  have hdim : pb.dim = finrank ℚ F := pb.finrank.symm
  obtain ⟨MvPolyIsHomogCond, hMaxHouse⟩ : ∃ H : ℝ, H = max 1 (house (θ : F)) := ⟨_, rfl⟩
  have hLeMaxLeftEq_32 : (1 : ℝ) ≤ MvPolyIsHomogCond := hMaxHouse ▸ le_max_left _ _
  have hnle := dimBound_5 pb n hn MvPolyIsHomogCond hLeMaxLeftEq_32 (hpb ▸ hMaxHouse ▸ le_max_right _ _)
  rw [hdim] at hnle
  have hn0Aux : n ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hn, h0, Int.cast_zero]
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h
    apply hc
    have : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at this
    exact this
  have inlInr : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have real32 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, hMulMemAdjoin, hs⟩ := mulEqHouse θ pb hpb n hn s₀ (Ideal.absNorm (Ideal.span {c}) : ℤ)
    (by exact_mod_cast Nat.pos_of_ne_zero real32)
  rw [← hMaxHouse] at hs
  push_cast at hMulMemAdjoin hs
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs h
  have hLogEqLogNonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hL : logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
  have hL1Aux : 1 ≤ logDiscr F := by rw [hL]; linarith
  have hsq1 : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD1
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h2Aux_3 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ (by norm_num)
  have hFinrankEqBy_28 : MvPolyIsHomogCond ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [hMaxHouse, pow_add]
    apply max_le
    · nlinarith
    · nlinarith
  have hLog3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqBy_318 : Real.log MvPolyIsHomogCond ≤ (finrank ℚ F + 3) * logDiscr F := by
    have e1 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) = ((finrank ℚ F : ℝ) + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
      push_cast
      ring
    have e2 := Real.log_le_log (by linarith) hFinrankEqBy_28
    rw [e1] at e2
    have e3A := mul_le_mul_of_nonneg_left hLog3 (by positivity : (0 : ℝ) ≤ (finrank ℚ F : ℝ) + 2)
    have e4 := mul_nonneg hd0Aux hLogEqLogNonneg_3
    rw [hL]
    nlinarith
  have heB : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold arithmeticAbelianHeights_7
    push_cast
    ring
  refine ⟨s, (n : 𝓞 F) * t₀ + g * w * a, n * (Ideal.absNorm (Ideal.span {a, c}) : ℤ), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hn0Aux (by exact_mod_cast inlInr)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * hMulMemAdjoin + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn0Aux)
    have hNpos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero inlInr
    push_cast
    rw [abs_mul, Real.log_mul hnpos.ne' (by positivity), Nat.abs_cast, heB]
    have hLogLeAdd_2 : Real.log |(n : ℝ)| ≤ (2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ))) * (Real.log 2 + Real.log MvPolyIsHomogCond) := by
      have := Real.log_le_log hnpos hnle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
      push_cast at this
      exact this
    have hA : (0 : ℝ) ≤ 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) := by positivity
    have f1 := mul_le_mul_of_nonneg_left (add_le_add hLog3 hLogEqBy_318) hA
    have f2 := mul_le_mul_of_nonneg_left hL1Aux hA
    have aevalEqEvalEval : 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) * ((finrank ℚ F : ℝ) + 4) ≤ 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Aux hd0Aux) hd0Aux, mul_nonneg hd0Aux hd0Aux]
    have f3A := mul_le_mul_of_nonneg_right aevalEqEvalEval (by linarith : (0 : ℝ) ≤ logDiscr F)
    nlinarith
  · have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have onePoint_30 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2   real32
    have hFinrankEqOneLePow_2 : 1 ≤ MvPolyIsHomogCond ^ finrank ℚ F := one_le_pow₀ hLeMaxLeftEq_32
    have hX1 : 1 ≤ (finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * MvPolyIsHomogCond ^ finrank ℚ F) := by
      have := one_le_mul_of_one_le_of_one_le    onePoint_30 hFinrankEqOneLePow_2
      exact one_le_mul_of_one_le_of_one_le hd1Aux this
    have hMulEqCastLe := idealLeMax                     c
    have hLogBound_73 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ finrank ℚ F * Real.log (max 1 (house    (c : F))) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by linarith) hMulEqCastLe
    have hLogEqBy := Real.log_le_sub_one_of_pos  (by linarith : (0 : ℝ) < finrank ℚ F)
    have g1 := mul_le_mul_of_nonneg_left hLogEqBy_318 hd0Aux
    have g2 := mul_le_mul_of_nonneg_left hL1Aux hd0Aux
    have aevalEqEvalEval : (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) + 4) ≤ 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Aux hd0Aux) hd0Aux, mul_nonneg hd0Aux hd0Aux]
    have contMap := mul_le_mul_of_nonneg_right aevalEqEvalEval (by linarith : (0 : ℝ) ≤ logDiscr F)
    unfold varLocalHeight
    rw [heB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * MvPolyIsHomogCond ^ finrank ℚ F)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log (finrank ℚ F : ℝ) + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + finrank ℚ F * Real.log MvPolyIsHomogCond := by
          rw [Real.log_mul (by positivity) (by  positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by nlinarith
end Arithmetic.F
end
end

section -- P.M14514
noncomputable section
namespace Arithmetic.F
open NumberField Module IsDedekindDomain Height
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明 1 < v.valuation F x⁻¹。 -/ theorem oneLtVal_2 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 := mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)
/-- 改写后证明关于Function.Injective的断言。 -/ theorem injectiveFinitePlace :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this
/-- 化简后得到赋值的不等关系。 -/ theorem heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hvAux
  simp only [Set.mem_ofPred_eq] at hvAux
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne hvAux with h | h
  · exact Or.inr (oneLtVal_2 hx h)
  · exact Or.inl h
/-- 给出 (Ideal.absNorm v.asIdeal : ℝ) 的上界。 -/ theorem idealLeFinitePlace {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (hvAux : v.valuation F x < 1) : (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have hNeA : v.valuation F x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation F x⁻¹ := oneLtVal_2 hx hvAux
  have hu : 1 < WithZero.unzero hNeA := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero hNeA) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hNeA]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN (by
      rw [← WithZero.toAdd_unzero_eq_log hNeA]
      exact hn)
/-- 以 logHeight₁ y 为上界。 -/ theorem heightOneSpectrumLeLogHeight_2 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := (heightOneSpectrumDistinct_3 hy).subset (fun v hvAux => ne_of_lt hvAux)
  have hz0Aux : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace F, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace F => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hz0Aux).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F)
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1} := injectiveFinitePlace.injOn
  have hprodA : (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) = ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v hvAux
        have hvSAux : v.valuation F y < 1 := hS.mem_toFinset.mp hvAux
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((idealLeFinitePlace hy v hvSAux).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) := by
        rw [hprodA, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        show _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace F, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace F, max (w y⁻¹) 1 := by
          rw [hprodA]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)
/-- 用反证法证明赋值的比较关系。 -/ theorem valuationLtOne_193 {X : F} (hAddNeZero_5 : 1 + X ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F (maxLeRange X) ≠ 1 ∨ v.valuation F (maxLeRange X - 1) ≠ 1) :
    (v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1) ∨ v.valuation F (2 * (1 + X)) < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hX, hX1⟩, hZModEqLinearCombination⟩ := hc
  have hEquivEqBy : v.valuation F 2 ≤ 1 := by
    have := (v.valuation F).map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have hValEq_57 : v.valuation F (1 + X) ≤ 1 := by
    have := (v.valuation F).map_add 1 X
    rwa [map_one, hX, max_self] at this
  rw [map_mul] at hZModEqLinearCombination
  have h2 : v.valuation F 2 = 1 := le_antisymm hEquivEqBy (hZModEqLinearCombination.trans (mul_le_of_le_one_right' hValEq_57))
  have hAddNeZero_4 : v.valuation F (1 + X) = 1 := by
    refine le_antisymm hValEq_57 ?_
    rw [h2, one_mul] at hZModEqLinearCombination
    exact hZModEqLinearCombination
  have e1 : maxLeRange X = 2 * 2 * X / (1 + X) ^ 2 := by unfold maxLeRange; norm_num
  have e2 : maxLeRange X - 1 = -((X - 1) ^ 2) / (1 + X) ^ 2 := by unfold maxLeRange; field_simp; ring
  rcases h with h | h
  · apply h
    rw [e1, map_div₀, map_mul, map_mul, map_pow, h2, hX, hAddNeZero_4]
    simp
  · apply h
    rw [e2, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, hAddNeZero_4]
    simp
/-- 用线性估计证明条件 NumFieldAbcStatementCond_3。 -/ theorem finrankCastPos_7 : NumFieldAbcStatementCond_3 := by
  intro F _ _ X hClBallMem hX1 hXDistinct_2
  classical
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hAddNeZero_4 : 1 + X ≠ 0 := fun h => hXDistinct_2 (by linear_combination h)
  have hSubNeSubNeZero_6 : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hu0 : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero hAddNeZero_4
  have hfX : {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    ((heightOneSpectrumDistinct_3 hClBallMem).union (heightOneSpectrumDistinct_3 hSubNeSubNeZero_6)).subset
      (fun v hvAux => hvAux)
  have hAlgEqEval2 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (heightOneSpectrumDistinct_3 hu0).subset (fun v hvAux => ne_of_lt hvAux)
  have hsub : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (maxLeRange X) ≠ 1 ∨ v.valuation F (maxLeRange X - 1) ≠ 1} ⊆
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1} := fun v hvAux => valuationLtOne_193 hAddNeZero_4 v hvAux
  have hUnionEq_2 := (hfX.union hAlgEqEval2).subset hsub
  have hT := heightOneSpectrumLeLogHeight_2 hu0
  have domDeg : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hh1Impl : logHeight₁ (1 + X) ≤ finrank ℚ F * Real.log 2 + logHeight₁ X := by
    have := logHeight₁_add_le (1 : F) X
    rw [logHeight₁_one, domDeg] at this
    linarith
  have hh2Impl : logHeight₁ (2 : F) ≤ finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, domDeg] at this
    rw [e]
    linarith
  have hAevalNeRightNeZeroOfMul_2 := logHeight₁_mul_le (2 : F) (1 + X)
  have diffExp : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := mul_le_of_le_one_right hd.le diffExp.le
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := fun v => Real.log_natCast_nonneg _
  have key : ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (maxLeRange X) ≠ 1 ∨ v.valuation F (maxLeRange X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) + ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hUnionEq_2, finsum_mem_eq_finite_toFinset_sum _ hfX, finsum_mem_eq_finite_toFinset_sum _ hAlgEqEval2]
    have hu := Finset.sum_union_inter (s₁ := hfX.toFinset) (s₂ := hAlgEqEval2.toFinset)
      (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal : ℝ))
    have h0 : 0 ≤ ∑ v ∈ hfX.toFinset ∩ hAlgEqEval2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := Finset.sum_nonneg (fun v _ => hg v)
    have hle : ∑ v ∈ hUnionEq_2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ hfX.toFinset ∪ hAlgEqEval2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hg v)
      intro v hvAux
      rw [Set.Finite.mem_toFinset] at hvAux
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub hvAux
    linarith
  unfold AbcStatement.logarithmicRadical AbcStatement.ht
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (maxLeRange X) ≠ 1 ∨ v.valuation F (maxLeRange X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤ (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F + logHeight₁ X / finrank ℚ F + 2
  rw [← add_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith
end Arithmetic.F
end
end

section -- P.M50505
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
section aux
variable {F : Type} [Field F] [NumberField F]
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_452 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 用线性估计证明 1 ≤ logDiscr F。 -/ theorem oneLeLogDiscr_2 : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
/-- 改写后证明 w x ≤ house x。 -/ theorem houseBound_14 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h
/-- 逐步推得 varLocalHeight x ≤ L。 -/ theorem lBound_8 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : varLocalHeight x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L
/-- 逐步推得 Real.log (w (x : F)) ≤ varLocalHeight x。 -/ theorem logBound_676 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ varLocalHeight x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold varLocalHeight
  exact Real.log_le_log hpos ((houseBound_14 w _).trans (le_max_right _ _))
/-- 改写后证明左端表达式等于 logNorm x。 -/ theorem infinitePlaceEqNormFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
/-- 求出 ∑ w : InfinitePlace F, (w.mult : ℝ) 的等价表达式。 -/ theorem infinitePlaceEqFinrank_4 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq
/-- 分情况证明 (1 : ℝ) ≤ w.mult。 -/ theorem multBound_5 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num
/-- 改写后证明 w (k : F) = k。 -/ theorem kEq_7 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
end aux
/-- 清除分母后证明条件 ArithCond_272。 -/ theorem finrankFinrankPos_37 : ArithCond_272 := by
  classical
  intro matrixCond_93 _ F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have inlInr : 0 ≤ logNorm y := by
    unfold logNorm
    apply Real.log_nonneg
    have : Algebra.norm ℤ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
    exact_mod_cast Int.one_le_abs this
  have hOneLeLogDiscr : 1 ≤ logDiscr F := oneLeLogDiscr_2
  set g : InfinitePlace F → ℝ := fun w => (logNorm y / finrank ℚ F - Real.log (w (y : F))) / r with finitePlaceLog_9
  have hrgImpl : ∀ w : InfinitePlace F, (r : ℝ) * g w = logNorm y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [finitePlaceLog_9]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w = ((w.mult : ℝ) * (logNorm y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [finitePlaceLog_9]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, infinitePlaceEqFinrank_4, infinitePlaceEqNormFinrank y hy]
    have : (finrank ℚ F : ℝ) * (logNorm y / finrank ℚ F) = logNorm y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) = finrank ℚ F * logDiscr F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * logDiscr F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, infinitePlaceEqFinrank_4, hg, add_zero]
  have hprodA : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top] <;> simp
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := matrixCond_93 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) hprodA
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have hLogEqBy_94 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ logDiscr F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hLogEqBy_94 w])
  have hsplit : logNorm ζ = finrank ℚ F * logDiscr F + ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) := by
    rw [← infinitePlaceEqNormFinrank ζ hValueNonneg_2, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have logAux_155 : logNorm ζ ≤ finrank ℚ F * logDiscr F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have hInfinitePlace_12 : ∀ w : InfinitePlace F, ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤
        Real.log (w (ζ : F)) - (logDiscr F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤ 0 := Finset.sum_nonpos fun w' _ => hρ w'
    have hm := multBound_5 w
    have hneg : Real.log (w (ζ : F)) - (logDiscr F + g w) ≤ 0 := by linarith [hLogEqBy_94 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ Real.log (w (ζ : F)) - (logDiscr F + g w) := by
      nlinarith
    linarith
  have hn0Aux : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 hValueNonneg_2
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hInstFintypeNeZero : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hn0Aux
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ hInstFintypeNeZero)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 hn0Aux
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact logAux_155
  · refine lBound_8 (add_nonneg (div_nonneg inlInr hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) = Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log hInfinitePlaceEq_3]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hLogEqBy_94 w) hr'.le
    rw [mul_add, hrgImpl w] at h1
    linarith
  · refine lBound_8 (add_nonneg (div_nonneg (valueNonneg_452 y) hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have hFinsuppEq_2 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hInfinitePlaceEq_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have hMulEqNorm_2 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [kEq_7, hk]
    have hLogEq_40 : Real.log (w (α : F)) = logNorm ζ - Real.log (w (ζ : F)) := by
      unfold logNorm
      rw [← hMulEqNorm_2, Real.log_mul hFinsuppEq_2.ne' hInfinitePlaceEq_3.ne']
      ring
    have hEvalEqZero : -g w ≤ varLocalHeight y / r := by
      have h1 : Real.log (w (y : F)) ≤ varLocalHeight y := logBound_676 y hy w
      have h2 : 0 ≤ logNorm y / finrank ℚ F := div_nonneg inlInr hd.le
      have h3 : -g w = (Real.log (w (y : F)) - logNorm y / finrank ℚ F) / r := by
        simp only [finitePlaceLog_9]
        ring
      rw [h3]
      gcongr
      linarith
    refine (Real.log_le_iff_le_exp hFinsuppEq_2).1 ?_
    have := hInfinitePlace_12 w
    rw [hLogEq_40, hsplit]
    linarith
end Arithmetic.F
end
end

section -- P.M91635
noncomputable section
namespace Arithmetic.F
open NumberField Module
section aux
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明 w x 非负。 -/ private lemma valueNonneg_222 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _
/-- 改写后证明 w (r : K) ≤ 1。 -/ private lemma oneBound_180 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r
/-- 用归纳法证明 w (y : K) ≤ max (w a) (w c) ^ n。 -/ private lemma maxBound_41 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_180 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1)) hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_222 w _) (pow_nonneg (le_max_of_le_left (valueNonneg_222 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)
end aux
section aux2
variable {K : Type} [Field K] [NumberField K]
/-- 选取 n 使 0 < n。 -/ private lemma powEqIdeal_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩
/-- 由双向不等式得到 max (w a) (w c) ^ n = w (g : K)。 -/
private lemma maxEq_40 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ) (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_41 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)
end aux2
section aux3
variable {K : Type} [Field K] [NumberField K]
/-- 清除分母后证明左端表达式等于 |((Algebra.norm ℤ c : ℤ) : ℝ)|。 -/ private lemma finitePlaceEq_2 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal_2 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKAux : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKAux)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_222 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKAux, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_40 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n = ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqImpl : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) = ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqImpl, ← map_pow (Algebra.norm ℚ) (c : K) n, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKAux)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 := finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  -- 清除分母，将等式或不等式化为整式运算。
  field_simp
end aux3
/-- 清除分母后证明条件 NumFieldFinrankCond_62。 -/ theorem finrankCastPos_2 : NumFieldFinrankCond_62 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * AbcStatement.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold AbcStatement.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have hLogEq_63 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hCEq_3 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  have hIdealEqPosOfNeZero_2 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hNBound_5 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hFinitePlaceEq_5 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff hIdealEqPosOfNeZero_2.ne']; exact finitePlaceEq_2 a c hc
  rw [Real.log_mul hinf.ne' (by rw [hFinitePlaceEq_5]; exact (div_pos hNBound_5 hIdealEqPosOfNeZero_2).ne'), hFinitePlaceEq_5,
    Real.log_div hNBound_5.ne' hIdealEqPosOfNeZero_2.ne', hLogEq_63]
  unfold logNorm
  ring
end Arithmetic.F
end
end
