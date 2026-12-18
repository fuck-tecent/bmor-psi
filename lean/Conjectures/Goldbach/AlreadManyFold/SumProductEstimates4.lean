import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates2

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadManyFold.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 从和集与积集的基数界提取局部赋值信息。 -/

/- P.M38984 -/
section
noncomputable section
namespace Corollaries.SumProduct.MkAddFilterTrueOfMemTheory
open Finset NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
/-- 证明两组条件等价。 -/ theorem updateIffAddSubgroup_2 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    localBalls P (Function.update n q (n q + 1)) a = localBalls P (Function.update n q (n q + 1)) a' ↔
      localBalls P n a = localBalls P n a' ∧ a - a' ∈ SubringOrderCond.addSubgroupAux_16 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨UnionSdiffOfSubsetATheory.corollariesSumProductEq P hle h, ?_⟩
    have h' := congrFun h q
    rw [SubringOrderCond.addSubgroupIff_5 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [SubringOrderCond.addSubgroupIff_5 q' _ a a' hq']
      by_cases hqqAux : q' = q
      · subst hqqAux
        simpa using hx
      · have h' := congrFun h q'
        rw [SubringOrderCond.addSubgroupIff_5 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne hqqAux] using h'
    · simp [localBalls, hq']
/-- 给出 localBalls P n (s - a) 的等价表达式。 -/ theorem subEq_183 (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : localBalls P n a = localBalls P n a') :
    localBalls P n (s - a) = localBalls P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [SubringOrderCond.addSubgroupIff_5 q _ _ _ hq]
    have h' := congrFun h q
    rw [SubringOrderCond.addSubgroupIff_5 q _ a a' hq] at h'
    have := (SubringOrderCond.addSubgroupAux_16 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [localBalls, hq]
/-- 取值为 QuotientAddGroup.mk a。 -/ abbrev addSubgroupAux_55 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1) :=
  QuotientAddGroup.mk a
/-- 证明两组条件等价。 -/ theorem addSubgroupIff_18 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    addSubgroupAux_55 n q a = addSubgroupAux_55 n q a' ↔ a - a' ∈ SubringOrderCond.addSubgroupAux_16 q (n q + 1) := by
  rw [addSubgroupAux_55, addSubgroupAux_55, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (SubringOrderCond.addSubgroupAux_16 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (SubringOrderCond.addSubgroupAux_16 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
/-- 证明两侧 condEntropy 的值相同。 -/ theorem updateEqAddSubgroup {Ω β : Type} (hL : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.condEntropy a (fun ω => (Y₀ ω, localBalls P n (a ω))) -
        μ.condEntropy a (fun ω => (Y₀ ω, localBalls P (Function.update n q (n q + 1)) (a ω))) =
      μ.condEntropy (fun ω => addSubgroupAux_55 n q (a ω)) (fun ω => (Y₀ ω, localBalls P n (a ω))) := by
  set x : Ω → K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1) := fun ω => addSubgroupAux_55 n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, localBalls P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, localBalls P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.condEntropy a Y = μ.condEntropy (fun ω => (a ω, x ω)) Y := by
    refine InjEqLeAntisymmTheory.linarEq hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.condEntropy a (fun ω => (Y ω, x ω)) = μ.condEntropy a Y' := by
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (updateIffAddSubgroup_2 P n hq _ _).2 ⟨h.1.2, (addSubgroupIff_18 n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (updateIffAddSubgroup_2 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (addSubgroupIff_18 n q _ _).2 hr.2⟩
  linarith
/-- 证明权重非负且总和为一。 -/ theorem matrixAux_213 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteLaw.uniformLaw], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [FiniteLaw.uniformLaw, this]
/-- 化简左端为 μ₁.massOf E。 -/ theorem mulEqAndTrueGt {Ω₁ Ω₂ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.1) = μ₁.massOf E := by
  rw [SumEqZeroIffOfNonposSumProductTheory.suppEq_6]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]
/-- 化简左端为 μ₂.massOf E。 -/ theorem mulEqTrueAndGt {Ω₁ Ω₂ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (E : Ω₂ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.2) = μ₂.massOf E := by
  rw [SumEqZeroIffOfNonposSumProductTheory.suppEq_6]
  unfold FiniteLaw.massOf
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]
/-- 给出 μ.condEntropy X Y 的等价表达式。 -/ theorem extIffGt {Ω α β : Type} (hL : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y = μ.condEntropy X (fun ω => ((), Y ω)) :=
  InjEqLeAntisymmTheory.leAntisymmEq_2 hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
/-- 证明 κ 所需的性质。 -/ theorem matrixStrictBound_2 (hL : EntropyRules) {ε κ κ' : ℝ} (hA : EntropyContraction ε κ) (A B C : Finset K) (σ : RefinementState K)
    (R₀ : ℕ) (hσ : σ.TerminalState P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((FiniteLaw.uniformLaw σ.A').productLaw (FiniteLaw.uniformLaw B)).fiberPairLaw fun ω => (ω.1 + ω.2, localBalls P σ.n ω.1)).massOf
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCond.addSubgroupAux_16 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := FiniteLaw.uniformLaw σ.A'
  set μ₂ := FiniteLaw.uniformLaw B
  set L := FiniteLaw.uniformLaw (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.IsProbability := matrixAux_213 hσ.1.2.1
  have h₂ : μ₂.IsProbability := matrixAux_213 hB
  have pr32 : (μ₁.productLaw μ₂).IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := mulEqAndTrueGt μ₁ μ₂ h₂ (fun _ => True)
    simp only [FiniteLaw.massOf, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have hMatrixEq_34 : L.IsProbability := matrixAux_213 (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, localBalls P n ω.1) with hW
  set x : K → K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1) := addSubgroupAux_55 n q with hx
  have hlt := MulNonposOfNonnegOfNonposCardPosTheory.updateLtLog P A B C σ ε κ' R₀ hσ hq
  have hPowLeJ_5 : σ.sumProductEntropy P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : RefinementState K).sumProductEntropy P B C =
      (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) W := by
    have e₁ : L.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P n ω.1)) =
        (μ₁.productLaw μ₂).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2, localBalls P n ω.1)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.matrixEq_564 σ.A' B C hC fun differentiableOnE => E (differentiableOnE.1, (differentiableOnE.1 + differentiableOnE.2, localBalls P n differentiableOnE.1))
    have e₂ : L.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P n' ω.1)) =
        (μ₁.productLaw μ₂).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2, localBalls P n' ω.1)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.matrixEq_564 σ.A' B C hC fun differentiableOnE => E (differentiableOnE.1, (differentiableOnE.1 + differentiableOnE.2, localBalls P n' differentiableOnE.1))
    have e₃ := updateEqAddSubgroup P hL pr32 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [RefinementState.sumProductEntropy, RefinementState.tripleLaw]
    linarith
  have hLam8 : σ.remainingEntropy P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : RefinementState K).remainingEntropy P B C =
      μ₁.condEntropy x (localBalls P n) + μ₂.condEntropy x (localBalls P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.condEntropy (fun ω => ω.1) (fun ω => localBalls P m ω.1) = μ₁.condEntropy (fun a => a) (localBalls P m) :=
      fun m => SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => by
        rw [SndSwapFstSwapTheory.matrixEq_564 σ.A' B C hC fun differentiableOnE => E (differentiableOnE.1, localBalls P m differentiableOnE.1)]
        exact mulEqAndTrueGt μ₁ μ₂ h₂ fun a => E (a, localBalls P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.condEntropy (fun ω => ω.2.1) (fun ω => localBalls P m ω.2.1) = μ₂.condEntropy (fun b => b) (localBalls P m) :=
      fun m => SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => by
        rw [SndSwapFstSwapTheory.matrixEq_564 σ.A' B C hC fun differentiableOnE => E (differentiableOnE.2, localBalls P m differentiableOnE.2)]
        exact mulEqTrueAndGt μ₁ μ₂ h₁ fun b => E (b, localBalls P m b)
    have singleIdentity := updateEqAddSubgroup P hL h₁ n hq (fun a => a) (fun _ => ())
    have evalIdentity := updateEqAddSubgroup P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← extIffGt hL h₁, ← extIffGt hL h₁, ← extIffGt hL h₁] at singleIdentity
    rw [← extIffGt hL h₂, ← extIffGt hL h₂, ← extIffGt hL h₂] at evalIdentity
    simp only [RefinementState.remainingEntropy, RefinementState.tripleLaw]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have hdetAux : (μ₁.productLaw μ₂).Determines W (fun ω => (localBalls P n ω.1, localBalls P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : localBalls P n ω.2 = localBalls P n ω'.2 := by
      rw [hb, hb', h.1]
      exact subEq_183 P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, addSubgroupAux_55, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have htRank : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCond.addSubgroupAux_16 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, addSubgroupIff_18])
  by_contra hle
  push Not at hle
  rw [← htRank] at hle
  have locAux_63 := hA μ₁ μ₂ x (localBalls P n) x (localBalls P n) W h₁ h₂ hdetAux hle
  rw [← hPowLeJ_5, ← hLam8] at locAux_63
  linarith
end Corollaries.SumProduct.MkAddFilterTrueOfMemTheory
end
end

/- P.M60159 -/
section
noncomputable section
namespace Corollaries.SumProduct.ProductSubsetProductCardSdiffAddTheory
open Finset Real NumberField IsDedekindDomain SubringOrderCond MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
/-- 证明两组条件等价。 -/ private lemma updateIffAddSubgroup {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    localBalls P (Function.update n q (n q + g)) a = localBalls P (Function.update n q (n q + g)) a' ↔
      localBalls P n a = localBalls P n a' ∧ a - a' ∈ addSubgroupAux_16 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨UnionSdiffOfSubsetATheory.corollariesSumProductEq P hle h, ?_⟩
    have h' := congrFun h q
    rw [addSubgroupIff_5 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [addSubgroupIff_5 q' _ a a' hq']
      by_cases hqqAux : q' = q
      · subst hqqAux; simpa using h'
      · have := congrFun h q'
        rw [addSubgroupIff_5 q' _ a a' hq'] at this
        simpa [Function.update_of_ne hqqAux] using this
    · simp [localBalls, hq']
/-- 证明两组条件等价。 -/ private lemma subIff_38 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    addSubgroupAux_21 q k x = addSubgroupAux_21 q k y ↔ x - y ∈ addSubgroupAux_16 q k := by
  constructor
  · intro h
    have hx : x ∈ addSubgroupAux_21 q k x := by simp [addSubgroupAux_21]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [addSubgroupAux_21, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (addSubgroupAux_16 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (addSubgroupAux_16 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this
section Laws
variable {Ω α β : Type}
/-- 证明所列各项条件熵条件。 -/ private lemma logNonneg_86 (hL : EntropyRules) (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) ∧
      μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have hdetAux : μ.Determines (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hdetAux
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have hMulMemAdjoin := InjEqLeAntisymmTheory.unfoldMatrixGt μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have hZImpl := (hL μ Z Y Y hμ).2.1
  have diffExp := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have hLog3 := diffExp.trans (key _)
  have e : μ.condEntropy X Y - μ.condEntropy X (fun ω => (Y ω, Z ω)) =
      μ.condEntropy Z Y - μ.condEntropy Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith
/-- 取值为 decide (ω ∈ t)。 -/ def corollariesSumProduct_2 (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)
/-- 证明含条件熵的等式。 -/ private lemma matrixEq_1193 (s t u : Finset Ω) (htsAux : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (FiniteLaw.uniformLaw t).condEntropy X Y + (#u / #s : ℝ) * (FiniteLaw.uniformLaw u).condEntropy X Y =
      (FiniteLaw.uniformLaw s).condEntropy X (fun ω => (Y ω, corollariesSumProduct_2 t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (DecideEqFalseIffNotNegMulLogMulTheory.matrixEq_789 s t htsAux X Y).symm
end Laws
omit [Field K] [NumberField K] in
/-- 证明含条件熵的等式。 -/ private lemma corollariesSumProductGt {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (FiniteLaw.uniformLaw (A₁ ×ˢ B ×ˢ C)).condEntropy (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (FiniteLaw.uniformLaw B).condEntropy X Y := by
  refine SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _ fun E => ?_
  rw [SndSwapFstSwapTheory.matrixEqFilter, SndSwapFstSwapTheory.matrixEqFilter]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      (#A₁) * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp
/-- 以 2 * Real.log 2 / (ε * κ₂) 作为左端的上界。 -/ theorem liftLeLog_2 (hE : EntropyRules) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.TerminalState P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => addSubgroupAux_21 q (σ.n q + lift Δ) a = x₀ (localBalls P σ.n a))) :
    (σ.tripleLaw B C).condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have hvAux := hst.1
  have hA' : σ.A'.Nonempty := hvAux.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, analyticAtEqEval]; omega
  set g := lift Δ with hgdef
  set A₁ := σ.A'.filter fun a => addSubgroupAux_21 q (σ.n q + g) a = x₀ (localBalls P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have hHAEq : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have hAbsOfPos : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ hHAEq) hx₀
    exact_mod_cast this
  have hstepA := UnionSdiffOfSubsetATheory.lamAux_52 P A C σ hvAux (filter_subset _ _) hAbsOfPos hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have htsAux : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hAEqLeTrans : (#σ.A' : ℝ) ≠ 0 := hHAEq.ne'
  have hCardProduct : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hCardProduct_2 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (FiniteLaw.uniformLaw s).IsProbability := MkAddFilterTrueOfMemTheory.matrixAux_213 (hA'.product (hB.product hC))
  have hμt : (FiniteLaw.uniformLaw t).IsProbability := MkAddFilterTrueOfMemTheory.matrixAux_213 (hAbsOfPos.product (hB.product hC))
  have addEqRange : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (FiniteLaw.uniformLaw t).condEntropy X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (FiniteLaw.uniformLaw ((σ.A' \ A₁) ×ˢ B ×ˢ C)).condEntropy X Y =
      (FiniteLaw.uniformLaw s).condEntropy X (fun ω => (Y ω, corollariesSumProduct_2 t ω)) := by
    intro α β X Y
    rw [← matrixEq_1193 s t u htsAux hu' X Y, hCardProduct, hCardProduct_2]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, localBalls P σ.n a = localBalls P σ.n a' → localBalls P n' a = localBalls P n' a' := by
    intro a ha a' ha' h
    rw [hn', updateIffAddSubgroup σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← subIff_38, h1, h2, h]
  have hdetAux : ∀ {γ : Type} (S : K × K × K → γ),
      (FiniteLaw.uniformLaw t).condEntropy (fun ω => ω.1) (fun ω => (S ω, localBalls P n' ω.1)) =
        (FiniteLaw.uniformLaw t).condEntropy (fun ω => ω.1) (fun ω => (S ω, localBalls P σ.n ω.1)) := by
    intro γ S
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hSc4 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, UnionSdiffOfSubsetATheory.corollariesSumProductEq P hnn h.2⟩
    · intro ω hω ω' hSc4 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 hSc4).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (FiniteLaw.uniformLaw t).condEntropy (fun ω => ω.1) (fun ω => localBalls P n' ω.1) =
      (FiniteLaw.uniformLaw t).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) := by
    refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' hSc4 h
      exact UnionSdiffOfSubsetATheory.corollariesSumProductEq P hnn h
    · intro ω hω ω' hSc4 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 hSc4).1 h
  have hLogNonneg_2 : σ.sumProductEntropy P B C - RefinementState.weightedMean σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (RefinementState.sumProductEntropy P B C) =
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, localBalls P σ.n ω.1), corollariesSumProduct_2 t ω))) +
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), corollariesSumProduct_2 t ω))) := by
    rw [← addEqRange, ← addEqRange]
    simp only [RefinementState.weightedMean, RefinementState.sumProductEntropy, RefinementState.tripleLaw]
    rw [hdetAux (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) (corollariesSumProduct_2 t)
  have hb2 := logNonneg_86 hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (corollariesSumProduct_2 t)
  have hSphereMem := MulNonposOfNonnegOfNonposCardPosTheory.mulLeLog_11 P A B C σ _ _ ε hε.le hstepA hnc (by rw [hLogNonneg_2]; linarith)
  rw [hLogNonneg_2] at hSphereMem
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have hLam8 : σ.remainingEntropy P B C - RefinementState.weightedMean σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (RefinementState.remainingEntropy P B C) =
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1) (fun ω => (localBalls P σ.n ω.1, corollariesSumProduct_2 t ω))) +
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) -
        (t₁ * (FiniteLaw.uniformLaw t).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P n' ω.2.1) +
          t₂ * (FiniteLaw.uniformLaw u).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1))) +
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, corollariesSumProduct_2 t ω))) +
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, corollariesSumProduct_2 t ω))) +
      ((FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (FiniteLaw.uniformLaw s).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), corollariesSumProduct_2 t ω))) := by
    rw [← addEqRange, ← addEqRange, ← addEqRange, ← addEqRange]
    simp only [RefinementState.weightedMean, RefinementState.remainingEntropy, RefinementState.tripleLaw]
    rw [hdet']
    ring
  have hc1 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) (corollariesSumProduct_2 t)
  have hc3 := logNonneg_86 hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (corollariesSumProduct_2 t)
  have hc4Impl := logNonneg_86 hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (corollariesSumProduct_2 t)
  have complexAux_9 := logNonneg_86 hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (corollariesSumProduct_2 t)
  have comapEqEq_36 := corollariesSumProductGt σ.A' B C hA' hC (fun b => b) (fun b => localBalls P σ.n b)
  have hIsNilpotentEqSub := corollariesSumProductGt A₁ B C hAbsOfPos hC (fun b => b) (fun b => localBalls P n' b)
  have log5 := corollariesSumProductGt σ.A' B C hA' hC (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => localBalls P σ.n b)
  have hMatrixEq_153 : t₂ * (FiniteLaw.uniformLaw u).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) =
      t₂ * (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | hNeA
    · simp [ht₂, he]
    · rw [corollariesSumProductGt (σ.A' \ A₁) B C hNeA hC (fun b => b) (fun b => localBalls P σ.n b)]
  have hμB : (FiniteLaw.uniformLaw B).IsProbability := MkAddFilterTrueOfMemTheory.matrixAux_213 hB
  have hMatrixGt_5 : (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P σ.n b) -
      (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P n' b) =
      (FiniteLaw.uniformLaw B).condEntropy (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => localBalls P σ.n b) := by
    have c1 := (hE (FiniteLaw.uniformLaw B) (fun b => b) (fun b => localBalls P σ.n b) (fun b => addSubgroupAux_21 q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (FiniteLaw.uniformLaw B) (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => localBalls P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (FiniteLaw.uniformLaw B) (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => (localBalls P σ.n b, b))
      (fun b => addSubgroupAux_21 q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have equivPerm := InjEqLeAntisymmTheory.unfoldMatrixGt (FiniteLaw.uniformLaw B) (fun b => b) (fun b => addSubgroupAux_21 q (σ.n q + g) b)
      (fun b => localBalls P σ.n b)
    have cg : (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => (localBalls P σ.n b, addSubgroupAux_21 q (σ.n q + g) b)) =
        (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P n' b) := by
      refine InjEqLeAntisymmTheory.leAntisymmEq_2 hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', updateIffAddSubgroup σ.n hq hg]
        exact ⟨h.1, (subIff_38 q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', updateIffAddSubgroup σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (subIff_38 q _ b b').2 h.2⟩
    linarith
  have hAddEq_156 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq hAEqLeTrans]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => addSubgroupAux_21 q (σ.n q + g) a = x₀ (localBalls P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have hH0 := (hE (FiniteLaw.uniformLaw B) (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => localBalls P σ.n b)
    (fun b => b) hμB).1
  have ht1Aux : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ hHAEq]; exact hx₀
  show (FiniteLaw.uniformLaw s).condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + g) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) ≤ _
  rw [log5]
  rw [hLam8, hMatrixEq_153, hIsNilpotentEqSub, comapEqEq_36] at hSphereMem
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (FiniteLaw.uniformLaw B).condEntropy (fun b => addSubgroupAux_21 q (σ.n q + g) b) (fun b => localBalls P σ.n b)
  have htermA : t₁ * H ≤ (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P σ.n b) -
      (t₁ * (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P n' b) +
        t₂ * (FiniteLaw.uniformLaw B).condEntropy (fun b => b) (fun b => localBalls P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← hMatrixGt_5]
    ring_nf
    linarith
  have hMulEqMulLeMulOfNonnegRight_14 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right ht1Aux hH0
  nlinarith [hc1.1, hc3.1, hc4Impl.1, complexAux_9.1, hb1.2, hb2.2]
end Corollaries.SumProduct.ProductSubsetProductCardSdiffAddTheory
end
end

/- P.M90936 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical
namespace FiniteLaw
variable {Ω α β γ : Type}
/-- 用事件权重定义 arithmeticOrder_15。 -/ private def arithmeticOrder_15 (μ : FiniteLaw Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.massOf fun ω' => X ω' = X ω
/-- 证明条件 arithmeticOrder_15。 -/ private lemma suppEq_19 (μ : FiniteLaw Ω) (X : Ω → α) (ω : Ω) :
    arithmeticOrder_15 μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold arithmeticOrder_15 massOf
  rw [Finset.sum_filter]
/-- 给出 μ.entropyOf X 的等价表达式。 -/ private lemma suppEq_2 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, -(μ.w ω * log (arithmeticOrder_15 μ X ω)) := by
  unfold arithmeticOrder_15
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold entropyOf
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.massOf fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.massOf fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, massOf, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring
/-- 证明 μ.w ω ≤ arithmeticOrder_15 μ X ω。 -/ private lemma singleLeSumMemFilterLe_3 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ arithmeticOrder_15 μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 估计 arithmeticOrder_15 μ Y ω 的上界。 -/ private lemma sumLeSumOfSubsetOfNonnegMemFilterLe (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {X : Ω → α} {Y : Ω → β}
    (h : μ.Determines Y X) {ω : Ω} (hω : ω ∈ μ.supp) : arithmeticOrder_15 μ Y ω ≤ arithmeticOrder_15 μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hSc4 => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hSc4
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩
/-- 证明 μ.entropyOf X = μ.entropyOf Y。 -/ private lemma suppEqSumCongrEq (μ : FiniteLaw Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.entropyOf X = μ.entropyOf Y := by
  rw [suppEq_2, suppEq_2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [arithmeticOrder_15, massOf]
  rw [Finset.filter_congr fun ω' hSc4 => h ω hω ω' hSc4]
/-- 化简左端为 1。 -/ private lemma suppEq_11 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.massOf (fun ω => X ω = x) = 1 := by
  unfold massOf
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]
/-- 估计 μ.entropyOf X 的上界。 -/ private lemma logBound_543 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) :
    μ.entropyOf X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have hNeA : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (hNeA.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.massOf fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (valueNonneg_44 μ hμ _))
  have hs : ∑ x ∈ t, μ.massOf (fun ω => X ω = x) = 1 := suppEq_11 μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold entropyOf
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this
/-- 证明 μ.condEntropy X Y 非负。 -/ private lemma valueNonneg_372 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.condEntropy X Y := by
  rw [condEntropy, suppEq_2, suppEq_2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω ≤ arithmeticOrder_15 μ Y ω :=
    sumLeSumOfSubsetOfNonnegMemFilterLe μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith
/-- 证明关于有限和的条件。 -/ private lemma suppEq_12 (μ : FiniteLaw Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / arithmeticOrder_15 μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / arithmeticOrder_15 μ X ω =
      μ.w ω / μ.massOf fun ω' => X ω' = x := by
    intro ω hω
    unfold arithmeticOrder_15
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.massOf fun ω' => X ω' = x)
/-- 以 1 作为有限和的上界。 -/ private lemma suppLeOne (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZImpl : μ.Determines Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have hexpAux : ∀ ω ∈ μ.supp, μ.w ω * (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [suppEq_19 μ (fun ω => (X ω, Y ω)) ω, suppEq_19 μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (hZImpl b hb ω hω hz).trans hy.symm
      have hp : arithmeticOrder_15 μ Y ω = arithmeticOrder_15 μ Y a := by unfold arithmeticOrder_15; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((hZImpl ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl hexpAux, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / arithmeticOrder_15 μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / arithmeticOrder_15 μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (valueNonneg_44 μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (suppEq_12 μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / arithmeticOrder_15 μ Y a * arithmeticOrder_15 μ Y a ≤ μ.w a
        by_cases hp0 : arithmeticOrder_15 μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2
/-- 证明 μ.condEntropy X Z ≤ μ.condEntropy X Y。 -/ private lemma corollariesSumProductLe (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hZImpl : μ.Determines Z Y) : μ.condEntropy X Z ≤ μ.condEntropy X Y := by
  have hT := suppLeOne μ hμ X Y Z hZImpl
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω /
      (arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (arithmeticOrder_15 μ Y ω) + log (arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω) -
        log (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω) - log (arithmeticOrder_15 μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (singleLeSumMemFilterLe_3 μ hμ Z hω)
    have p3A := h.trans_le (singleLeSumMemFilterLe_3 μ hμ Y hω)
    have primrecGtPair := h.trans_le (singleLeSumMemFilterLe_3 μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := arithmeticOrder_15 μ Y ω * arithmeticOrder_15 μ (fun ω => (X ω, Z ω)) ω /
      (arithmeticOrder_15 μ (fun ω => (X ω, Y ω)) ω * arithmeticOrder_15 μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul p3A.ne' primrecGtPair.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [condEntropy, condEntropy, suppEq_2, suppEq_2, suppEq_2, suppEq_2]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith
end FiniteLaw
open FiniteLaw in
/-- 证明条件 EntropyRules。 -/ theorem suppEqRefin : EntropyRules := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.condEntropy X Y ≤ μ.entropyOf X := by
    have h := corollariesSumProductLe μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.entropyOf (fun ω => (X ω, ())) = μ.entropyOf X :=
      suppEqSumCongrEq μ fun ω _ ω' _ => by simp
    have e2 : μ.entropyOf (fun _ : Ω => ()) = 0 := by
      rw [suppEq_2]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : arithmeticOrder_15 μ (fun _ : Ω => ()) ω = 1 := by
        unfold arithmeticOrder_15 massOf
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [condEntropy] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨valueNonneg_372 μ hμ X Y, hXY, logBound_543 μ hμ X, corollariesSumProductLe μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [condEntropy, sub_eq_zero]
    refine suppEqSumCongrEq μ fun ω hω ω' hSc4 => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' hSc4 ω hω e) e
  · have e1 : μ.entropyOf (fun ω => ((X ω, Z ω), Y ω)) = μ.entropyOf (fun ω => (X ω, (Y ω, Z ω))) :=
      suppEqSumCongrEq μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.entropyOf (fun ω => (Z ω, Y ω)) = μ.entropyOf (fun ω => (Y ω, Z ω)) :=
      suppEqSumCongrEq μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [condEntropy, e1, e2]
    ring
end Corollaries.SumProduct
end
end

/- P.M24736 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical
/-- 归纳得 lo * (1 / ρ) ^ card G ≤ m b。 -/ private theorem powBoundAux_1638 {m : ℤ → ℝ} (hm : Monotone m) {lo ρ : ℝ}
    (hLoBound_4 : ∀ l, lo ≤ m l) (hρ : 0 < ρ) (G : Finset ℤ) (hG : ∀ l ∈ G, m l ≤ ρ * m (l + 5))
    (hspImpl : ∀ x ∈ G, ∀ y ∈ G, x < y → x + 5 ≤ y) :
    ∀ b, (∀ x ∈ G, x + 5 ≤ b) → lo * (1 / ρ) ^ #G ≤ m b := by
  induction G using Finset.induction_on_max with
  | empty => intro b _; simpa using hLoBound_4 b
  | insert a s hasAux ih =>
    intro b hb
    have hasDerivAtGtSingle : a ∉ s := fun h => lt_irrefl a (hasAux a h)
    rw [Finset.card_insert_of_notMem hasDerivAtGtSingle, pow_succ, ← mul_assoc]
    have h1 : lo * (1 / ρ) ^ #s ≤ m a := by
      refine ih (fun l hl => hG l (Finset.mem_insert_of_mem hl))
        (fun x hx y hy => hspImpl x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) a
        (fun x hx => hspImpl x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (hasAux x hx))
    have h2 : m a ≤ ρ * m (a + 5) := hG a (Finset.mem_insert_self a s)
    have h3 : m (a + 5) ≤ m b := hm (hb a (Finset.mem_insert_self a s))
    have h4 : m a * (1 / ρ) ≤ m (a + 5) := by
      rw [mul_one_div, div_le_iff₀ hρ]; linarith
    calc lo * (1 / ρ) ^ #s * (1 / ρ) ≤ m a * (1 / ρ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ m b := h4.trans h3
/-- 估计 (card F : ℝ) * Real.log (1 / ρ) 的上界。 -/ private theorem logBound_686 {m : ℤ → ℝ} (hm : Monotone m) {lo hi ρ : ℝ} (hlo : 0 < lo)
    (hLoBound_4 : ∀ l, lo ≤ m l) (hHiBound : ∀ l, m l ≤ hi) (hρ : 0 < ρ) (F : Finset ℤ)
    (hF : ∀ l ∈ F, m l ≤ ρ * m (l + 5)) : (#F : ℝ) * Real.log (1 / ρ) ≤ 5 * Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans_le ((hLoBound_4 0).trans (hHiBound 0))
  have hMap_294 : ∀ r : ℤ, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ) ≤ Real.log (hi / lo) := by
    intro r
    set G := F.filter fun l => l % 5 = r
    obtain ⟨M, hM⟩ := G.bddAbove
    have key := powBoundAux_1638 hm hLoBound_4 hρ G
      (fun l hl => hF l (Finset.mem_filter.1 hl).1)
      (fun x hx y hy hxy => by
        have := (Finset.mem_filter.1 hx).2
        have := (Finset.mem_filter.1 hy).2
        omega)
      (M + 5) (fun x hx => by have := hM hx; omega)
    have hle : lo * (1 / ρ) ^ #G ≤ hi := key.trans (hHiBound _)
    have hpos : 0 < lo * (1 / ρ) ^ #G := by positivity
    have := Real.log_le_log hpos hle
    rw [Real.log_mul hlo.ne' (by positivity), Real.log_pow] at this
    rw [Real.log_div hhi.ne' hlo.ne']
    linarith
  have hcard : #F = ∑ r ∈ Finset.Ico (0 : ℤ) 5, #(F.filter fun l => l % 5 = r) :=
    Finset.card_eq_sum_card_fiberwise fun l _ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  rw [hcard, Nat.cast_sum, Finset.sum_mul]
  calc ∑ r ∈ Finset.Ico (0 : ℤ) 5, (#(F.filter fun l => l % 5 = r) : ℝ) * Real.log (1 / ρ)
      ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) 5, Real.log (hi / lo) := Finset.sum_le_sum fun r _ => hMap_294 r
    _ = 5 * Real.log (hi / lo) := by simp
/-- 证明 Int.clog 2 d' < Int.clog 2 d。 -/ private theorem clogStrictBound {d d' : ℝ} (hd' : 0 < d') (h : d' ≤ d / 2) :
    Int.clog 2 d' < Int.clog 2 d := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have hd : d ≤ ((2 : ℕ) : ℝ) ^ Int.clog 2 d := Int.self_le_zpow_clog h2 d
  have : d' ≤ ((2 : ℕ) : ℝ) ^ (Int.clog 2 d - 1) := by
    rw [zpow_sub_one₀ (by norm_num)]
    push_cast at hd ⊢
    linarith
  have := (Int.le_zpow_iff_clog_le h2 hd').mp this
  omega
/-- 证明所列各项最小值条件。 -/ private theorem minBound {t : ℝ} (h0 : 0 ≤ t) (h6Aux : t ≤ 6) :
    ((min ⌊t⌋₊ 5 : ℕ) : ℝ) ≤ t ∧ t ≤ ((min ⌊t⌋₊ 5 : ℕ) : ℝ) + 1 := by
  have hf : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le h0
  have hf' : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases le_total ⌊t⌋₊ 5 with h | h
  · rw [min_eq_left h]; exact ⟨hf, hf'.le⟩
  · rw [min_eq_right h]
    have : (5 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
    push_cast
    constructor <;> linarith
/-- 证明 (u - v) ^ 2 ≤ δ ^ 2 / 36。 -/ private theorem powBoundAux_1310 {δ u v w₀ : ℝ} (hδ : 0 < δ) (h1 : 0 ≤ (u - w₀) * 6 / δ)
    (h2 : (u - w₀) * 6 / δ ≤ 6) (h3 : 0 ≤ (v - w₀) * 6 / δ) (h4 : (v - w₀) * 6 / δ ≤ 6)
    (he : min ⌊(u - w₀) * 6 / δ⌋₊ 5 = min ⌊(v - w₀) * 6 / δ⌋₊ 5) : (u - v) ^ 2 ≤ δ ^ 2 / 36 := by
  obtain ⟨a1, a2⟩ := minBound h1 h2
  obtain ⟨b1A, b2A⟩ := minBound h3 h4
  rw [he] at a1 a2
  have k1A : (u - w₀) * 6 / δ - (v - w₀) * 6 / δ = (u - v) * 6 / δ := by ring
  have k2A : |(u - v) * 6 / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_one hδ] at k2A
  have k4 : 0 ≤ |u - v| := abs_nonneg _
  rw [← sq_abs]
  nlinarith
/-- 归纳得 (card S : ℝ) ≤ 36 ^ D。 -/ private theorem powBoundAux_1369 (S : Finset ℂ) (D : ℝ) (hD : 0 ≤ D)
    (hS : ∀ a ∈ S, (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D) : (#S : ℝ) ≤ 36 ^ D := by
  induction hn : #S using Nat.strong_induction_on generalizing S D with
  | _ n ih =>
  subst hn
  rcases le_or_gt #S 1 with h1 | h1
  · calc (#S : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ 36 ^ D := Real.one_le_rpow (by norm_num) hD
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  obtain ⟨natDegreeEqEval, hpq, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z => ‖z.1 - z.2‖) ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  have hp : natDegreeEqEval.1 ∈ S := (mem_product.mp hpq).1
  have hq : natDegreeEqEval.2 ∈ S := (mem_product.mp hpq).2
  set δ := ‖natDegreeEqEval.1 - natDegreeEqEval.2‖ with hδ
  have hle : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ δ := fun a ha b hb => hmax (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have hValEqZeroLtIff : 0 < δ := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (hle x hx y hy)
  have signE : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ δ / 2 ≤ ‖a - b‖ := by
    intro a ha
    have htriAux : δ ≤ ‖a - natDegreeEqEval.1‖ + ‖a - natDegreeEqEval.2‖ := by
      calc δ = ‖(a - natDegreeEqEval.2) - (a - natDegreeEqEval.1)‖ := by rw [hδ]; congr 1; ring
        _ ≤ ‖a - natDegreeEqEval.2‖ + ‖a - natDegreeEqEval.1‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    by_cases h : δ / 2 ≤ ‖a - natDegreeEqEval.1‖
    · refine ⟨natDegreeEqEval.1, hp, ?_, h⟩
      intro he
      rw [he, sub_self, norm_zero] at h
      linarith
    · refine ⟨natDegreeEqEval.2, hq, ?_, by linarith⟩
      intro he
      rw [he, sub_self, norm_zero, add_zero] at htriAux
      linarith
  have hD1 : 0 ≤ D - 1 := by
    obtain ⟨b, hb, hba, -⟩ := signE x hx
    have h3 : 1 ≤ #((S.erase x).image fun b => Int.clog 2 ‖x - b‖) :=
      card_pos.mpr ⟨_, mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩⟩
    have h4 := hS x hx
    have h5 : (1 : ℝ) ≤ (#((S.erase x).image fun b => Int.clog 2 ‖x - b‖) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨x₀, hSliceEqHmemS, hx₀⟩ := Finset.exists_min_image S (fun z => z.re) ⟨x, hx⟩
  obtain ⟨y₀, hByEq_156, hy₀⟩ := Finset.exists_min_image S (fun z => z.im) ⟨x, hx⟩
  set cell : ℂ → ℕ × ℕ :=
    fun z => (min ⌊(z.re - x₀.re) * 6 / δ⌋₊ 5, min ⌊(z.im - y₀.im) * 6 / δ⌋₊ 5) with hcell
  have hreImpl : ∀ a ∈ S, 0 ≤ (a.re - x₀.re) * 6 / δ ∧ (a.re - x₀.re) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.re - x₀.re := sub_nonneg.mpr (hx₀ a ha)
    have h1 : a.re - x₀.re ≤ δ := by
      have := Complex.abs_re_le_norm (a - x₀)
      rw [Complex.sub_re] at this
      linarith [le_abs_self (a.re - x₀.re), hle a ha x₀ hSliceEqHmemS]
    exact ⟨by positivity, by rw [div_le_iff₀ hValEqZeroLtIff]; linarith⟩
  have himAux : ∀ a ∈ S, 0 ≤ (a.im - y₀.im) * 6 / δ ∧ (a.im - y₀.im) * 6 / δ ≤ 6 := by
    intro a ha
    have h0 : 0 ≤ a.im - y₀.im := sub_nonneg.mpr (hy₀ a ha)
    have h1 : a.im - y₀.im ≤ δ := by
      have := Complex.abs_im_le_norm (a - y₀)
      rw [Complex.sub_im] at this
      linarith [le_abs_self (a.im - y₀.im), hle a ha y₀ hByEq_156]
    exact ⟨by positivity, by rw [div_le_iff₀ hValEqZeroLtIff]; linarith⟩
  have hValIff : ∀ a ∈ S, ∀ b ∈ S, cell a = cell b → ‖a - b‖ ≤ δ / 4 := by
    intro a ha b hb he
    simp only [hcell, Prod.mk.injEq] at he
    have hr := powBoundAux_1310 hValEqZeroLtIff (hreImpl a ha).1 (hreImpl a ha).2 (hreImpl b hb).1 (hreImpl b hb).2 he.1
    have hi := powBoundAux_1310 hValEqZeroLtIff (himAux a ha).1 (himAux a ha).2 (himAux b hb).1 (himAux b hb).2 he.2
    have hn : ‖a - b‖ ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [← not_lt]
    intro hc
    nlinarith [norm_nonneg (a - b)]
  have hstepA : ∀ c, ∀ a ∈ S.filter (fun z => cell z = c),
      (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤ D - 1 := by
    intro c a haTImpl
    have ha : a ∈ S := (mem_filter.mp haTImpl).1
    obtain ⟨b, hb, hba, hfarAux⟩ := signE a ha
    have hElimMembership : Int.clog 2 ‖a - b‖ ∈ (S.erase a).image fun b => Int.clog 2 ‖a - b‖ :=
      mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩
    have hsub : (((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) ⊆
        ((S.erase a).image fun b => Int.clog 2 ‖a - b‖).erase (Int.clog 2 ‖a - b‖) := by
      intro k hk
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hk
      obtain ⟨hMemEraseHa_2, hMemEraseHa⟩ := mem_erase.mp ha'
      obtain ⟨hGerm_2, hCoeffDistinct⟩ := mem_filter.mp hMemEraseHa
      refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨a', mem_erase.mpr ⟨hMemEraseHa_2, hGerm_2⟩, rfl⟩⟩
      have hpos : 0 < ‖a - a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hMemEraseHa_2))
      have hclAux : ‖a - a'‖ ≤ δ / 4 := hValIff a ha a' hGerm_2 ((mem_filter.mp haTImpl).2.trans hCoeffDistinct.symm)
      exact (clogStrictBound hpos (by linarith)).ne
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hElimMembership] at h1
    have h2 := hS a ha
    have h3 : 1 ≤ #((S.erase a).image fun b => Int.clog 2 ‖a - b‖) := card_pos.mpr ⟨_, hElimMembership⟩
    have h4 : (#(((S.filter (fun z => cell z = c)).erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) ≤
        (#((S.erase a).image fun b => Int.clog 2 ‖a - b‖) : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub h3]; exact_mod_cast h1
    linarith
  have hFilterEqBy_15 : ∀ c, (#(S.filter (fun z => cell z = c)) : ℝ) ≤ 36 ^ (D - 1) := by
    intro c
    have hlt : #(S.filter (fun z => cell z = c)) < #S := by
      apply card_lt_card
      rw [Finset.filter_ssubset]
      by_cases h : cell natDegreeEqEval.1 = c
      · refine ⟨natDegreeEqEval.2, hq, fun h' => ?_⟩
        have := hValIff natDegreeEqEval.1 hp natDegreeEqEval.2 hq (h.trans h'.symm)
        linarith
      · exact ⟨natDegreeEqEval.1, hp, h⟩
    exact ih _ hlt _ (D - 1) hD1 (hstepA c) rfl
  have hmaps : Set.MapsTo cell ↑S ↑(range 6 ×ˢ range 6) := by
    intro z _
    rw [mem_coe, mem_product, mem_range, mem_range]
    exact ⟨(min_le_right _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ c ∈ range 6 ×ˢ range 6, (#(S.filter (fun z => cell z = c)) : ℝ)
      ≤ ∑ _c ∈ range 6 ×ˢ range 6, (36 : ℝ) ^ (D - 1) := sum_le_sum fun c _ => hFilterEqBy_15 c
    _ = 36 ^ D := by
      rw [sum_const, card_product, card_range, nsmul_eq_mul, Real.rpow_sub_one (by norm_num : (36 : ℝ) ≠ 0)]
      push_cast
      ring
/-- 证明关于范数的条件。 -/ private theorem sumBound_132 {X : Finset ℂ} {ν : ℂ → ℝ} (hν : ∀ y ∈ X, 0 ≤ ν y) {x x' : ℂ} {r R : ℝ}
    (h₁ : 2 * r < ‖x - x'‖) (h₂ : ‖x - x'‖ + r ≤ R) :
    (∑ y ∈ X with ‖y - x‖ ≤ r, ν y) + (∑ y ∈ X with ‖y - x'‖ ≤ r, ν y) ≤ ∑ y ∈ X with ‖y - x‖ ≤ R, ν y := by
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_filter] at hy ⊢
      rcases hy with ⟨distAux_15, hy⟩ | ⟨distAux_15, hy⟩
      · exact ⟨distAux_15, by linarith [norm_nonneg (x - x')]⟩
      · refine ⟨distAux_15, ?_⟩
        calc ‖y - x‖ = ‖(y - x') + (x' - x)‖ := by congr 1; ring
          _ ≤ ‖y - x'‖ + ‖x' - x‖ := norm_add_le _ _
          _ ≤ R := by rw [norm_sub_rev x' x]; linarith
    · intro y hy _
      exact hν y (Finset.mem_filter.1 hy).1
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    have : ‖x - x'‖ ≤ ‖y - x'‖ + ‖y - x‖ := by
      calc ‖x - x'‖ = ‖(y - x') - (y - x)‖ := by congr 1; ring
        _ ≤ ‖y - x'‖ + ‖y - x‖ := norm_sub_le _ _
    linarith [hy.2, hy'.2]
/-- 证明所列情形至少成立一种。 -/ private theorem asLtMul {θ As clogAux_4 SubmodCompletionIterateCond clogAux_3 BsA finrankZModSubmodule CharZeroGeneralTypeCond clogAux_2 : ℝ} (hθ : 0 < θ) (hIcoMem : θ < 1 / 4)
    (hAs : 0 ≤ As) (hValueNonneg_136 : 0 ≤ clogAux_4) (hBs : 0 ≤ BsA) (hValueNonneg_70 : 0 ≤ finrankZModSubmodule) (hA : As + clogAux_4 ≤ SubmodCompletionIterateCond) (hA' : As + clogAux_4 ≤ clogAux_3)
    (hB : BsA + finrankZModSubmodule ≤ CharZeroGeneralTypeCond) (hB' : BsA + finrankZModSubmodule ≤ clogAux_2) (ha : (1 - θ) * SubmodCompletionIterateCond < As ∨ (1 - θ) * CharZeroGeneralTypeCond < BsA)
    (ha' : (1 - θ) * clogAux_3 < clogAux_4 ∨ (1 - θ) * clogAux_2 < finrankZModSubmodule) : As < 2 * θ * SubmodCompletionIterateCond ∨ BsA < 2 * θ * CharZeroGeneralTypeCond := by
  have hOneLeExp : 0 < 1 - θ := by linarith
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · exfalso
    have e₁ : (1 - θ) * (As + clogAux_4) ≤ (1 - θ) * SubmodCompletionIterateCond := mul_le_mul_of_nonneg_left hA hOneLeExp.le
    have e₂ : (1 - θ) * (As + clogAux_4) ≤ (1 - θ) * clogAux_3 := mul_le_mul_of_nonneg_left hA' hOneLeExp.le
    have e₃ : θ * (As + clogAux_4) ≤ (As + clogAux_4) / 4 := by nlinarith
    nlinarith
  · right
    have hDivLeOneEq : 0 ≤ clogAux_2 := by linarith
    have e₁ : BsA < θ * clogAux_2 := by linarith
    have e₂ : θ * clogAux_2 ≤ clogAux_2 / 4 := by nlinarith
    have e₃ : clogAux_2 < 2 * CharZeroGeneralTypeCond := by linarith
    have e₄ : θ * clogAux_2 < θ * (2 * CharZeroGeneralTypeCond) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · left
    have hClog_3 : 0 ≤ clogAux_3 := by linarith
    have e₁ : As < θ * clogAux_3 := by linarith
    have e₂ : θ * clogAux_3 ≤ clogAux_3 / 4 := by nlinarith
    have e₃ : clogAux_3 < 2 * SubmodCompletionIterateCond := by linarith
    have e₄ : θ * clogAux_3 < θ * (2 * SubmodCompletionIterateCond) := mul_lt_mul_of_pos_left e₃ hθ
    linarith
  · exfalso
    have e₁ : (1 - θ) * (BsA + finrankZModSubmodule) ≤ (1 - θ) * CharZeroGeneralTypeCond := mul_le_mul_of_nonneg_left hB hOneLeExp.le
    have e₂ : (1 - θ) * (BsA + finrankZModSubmodule) ≤ (1 - θ) * clogAux_2 := mul_le_mul_of_nonneg_left hB' hOneLeExp.le
    have e₃ : θ * (BsA + finrankZModSubmodule) ≤ (BsA + finrankZModSubmodule) / 4 := by nlinarith
    nlinarith
/-- 证明所列各项范数条件。 -/ private theorem monotoneGtSum {X : Finset ℂ} {ν : ℂ → ℝ} {lo : ℝ} (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y)
    (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) (k : ℤ) :
    Monotone (fun l : ℤ => ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, lo ≤ ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y) ∧
    (∀ l : ℤ, ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + k), ν y ≤ 1) := by
  have h0 : ∀ y ∈ X, 0 ≤ ν y := fun y hy => hlo.le.trans (hν y hy)
  refine ⟨fun l l' hll => ?_, fun l => ?_, fun l => ?_⟩
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · intro y hy _
      exact h0 y (Finset.mem_filter.1 hy).1
  · calc lo ≤ ν x := hν x hx
      _ ≤ _ := Finset.single_le_sum (f := ν) (fun y hy => h0 y (Finset.mem_filter.1 hy).1)
          (Finset.mem_filter.2 ⟨hx, by simp only [sub_self, norm_zero]; positivity⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y hy _ => h0 y hy)).trans hs
/-- 以 5 * Real.log (1 / lo) 作为左端的上界。 -/ private theorem ncardLeLog_3 {X : Finset ℂ} {ν : ℂ → ℝ} {θ lo : ℝ} (hIcoMem : θ < 1)
    (hlo : 0 < lo) (hν : ∀ y ∈ X, lo ≤ ν y) (hs : ∑ y ∈ X, ν y ≤ 1) {x : ℂ} (hx : x ∈ X) :
    ((sizesAux X ν θ x).ncard : ℝ) * θ ≤ 5 * Real.log (1 / lo) := by
  obtain ⟨hmono, hLoBound_4, hHiBound⟩ := monotoneGtSum hlo hν hs hx 0
  have hOneLeLo : lo ≤ 1 := (hLoBound_4 0).trans (hHiBound 0)
  have diffExp : 0 ≤ Real.log (1 / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  by_cases hfin : (sizesAux X ν θ x).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    have key := logBound_686 hmono hlo hLoBound_4 hHiBound (ρ := 1 - θ) (by linarith)
      hfin.toFinset (fun l hl => by
        rw [Set.Finite.mem_toFinset] at hl
        simp only [sizesAux, Set.mem_ofPred_eq] at hl
        simpa only [add_zero] using hl)
    have hLogEqBy_267 : θ ≤ Real.log (1 / (1 - θ)) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - θ by linarith)]
    calc (#(hfin.toFinset) : ℝ) * θ ≤ #(hfin.toFinset) * Real.log (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hLogEqBy_267 (Nat.cast_nonneg _)
      _ ≤ 5 * Real.log (1 / lo) := key
  · rw [Set.Infinite.ncard hfin]
    simp only [Nat.cast_zero, zero_mul]
    positivity
/-- 证明条件 NcardLogCond_2。 -/ theorem inlInrLog_2 : NcardLogCond_2 := by
  intro θ N X₁ X₂ ν₁ ν₂ hθ hIcoMem hN hν₁ hν₂ hs₁ hs₂
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  have hClog : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hLogEqLogLeLog_3 : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have hLogEq_24 : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by rw [one_div_one_div]
  have hLogLePow_20 : Real.log (1 / (1 / (N : ℝ) ^ 2)) = 2 * Real.log N := by
    rw [one_div_one_div, Real.log_pow]; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := ncardLeLog_3 (θ := θ) (by linarith) hClog hν₁ hs₁ hx
    rw [hLogEq_24] at this
    rw [le_div_iff₀ hθ]
    linarith
  · have := ncardLeLog_3 (θ := θ) (by linarith) hLogEqLogLeLog_3 hν₂ hs₂ hx
    rw [hLogLePow_20] at this
    rw [le_div_iff₀ hθ]
    linarith
  intro σ c hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hj : ⌊Real.logb 2 ‖c‖⌋ = Int.log 2 ‖c‖ := by exact_mod_cast Real.floor_logb_natCast (b := 2) hc0.le
  set j := ⌊Real.logb 2 ‖c‖⌋ with hJInvEqPow
  have hcj : (2 : ℝ) ^ j ≤ ‖c‖ := by
    rw [hj]; exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) hc0
  have hNormEqBy_7 : ‖c‖ < 2 * (2 : ℝ) ^ j := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) ‖c‖
    push_cast at this
    rw [zpow_add₀ two_ne_zero, zpow_one] at this
    rw [hj]
    linarith
  have hL : 0 < Real.log (1 / (2 * θ)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hD : 0 ≤ 15 * Real.log N / Real.log (1 / (2 * θ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hL.le
  apply powBoundAux_1369 _ _ hD
  intro a ha
  obtain ⟨ha₁, ha₂, hUnivGtGood⟩ : σ - a ∈ X₁ ∧ a * c ∈ X₂ ∧
      j ∉ Set.image2 (· - ·) (sizesAux X₂ ν₂ θ (a * c)) (sizesAux X₁ ν₁ θ (σ - a)) := by
    simp only [Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := ha
    exact ⟨by simpa using hy, h₂, h₃⟩
  obtain ⟨mono₁, lo₁, hi₁⟩ := monotoneGtSum hClog hν₁ hs₁ ha₁ (-2)
  obtain ⟨mono₂, lo₂, hi₂⟩ := monotoneGtSum hLogEqLogLeLog_3 hν₂ hs₂ ha₂ (j + -2)
  have hMulEqMulNonneg_16 : ∀ y ∈ X₁, 0 ≤ ν₁ y := fun y hy => hClog.le.trans (hν₁ y hy)
  have hMulEqMulNonneg_24 : ∀ y ∈ X₂, 0 ≤ ν₂ y := fun y hy => hLogEqLogLeLog_3.le.trans (hν₂ y hy)
  set S := ((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    j ∉ Set.image2 (· - ·) (sizesAux X₂ ν₂ θ (a * c)) (sizesAux X₁ ν₁ θ (σ - a))) with hS
  let m₁ : ℤ → ℝ := fun l => ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + -2), ν₁ y
  let m₂ : ℤ → ℝ := fun l => ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + (j + -2)), ν₂ y
  set L := (S.erase a).image fun b => Int.clog 2 ‖a - b‖ with hLdef
  have hsub : L ⊆ L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5)) ∪ L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5)) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hba, hbSAux⟩ := Finset.mem_erase.1 hb
    obtain ⟨hb₁, hb₂, hClog_6⟩ : σ - b ∈ X₁ ∧ b * c ∈ X₂ ∧
        j ∉ Set.image2 (· - ·) (sizesAux X₂ ν₂ θ (b * c)) (sizesAux X₁ ν₁ θ (σ - b)) := by
      simp only [hS, Finset.mem_filter, Finset.mem_image] at hbSAux
      obtain ⟨⟨y, hy, rfl⟩, h₂, h₃⟩ := hbSAux
      exact ⟨by simpa using hy, h₂, h₃⟩
    have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
    set k := Int.clog 2 ‖a - b‖ with hLogHeight_12
    set l := k + -2 with starAux_9
    have hu : (0 : ℝ) < 2 ^ l := zpow_pos two_pos l
    have hvAux : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    have hupAux : ‖a - b‖ ≤ 4 * (2 : ℝ) ^ l := by
      have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) ‖a - b‖
      push_cast at this
      rw [← hLogHeight_12, show k = l + 2 by omega, zpow_add₀ two_ne_zero] at this
      linarith
    have hlowAux : 2 * (2 : ℝ) ^ l < ‖a - b‖ := by
      have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hd
      push_cast at this
      rw [← hLogHeight_12, show k - 1 = l + 1 by omega, zpow_add₀ two_ne_zero, zpow_one] at this
      linarith
    have p₅ : (2 : ℝ) ^ (l + 5) = 32 * 2 ^ l := by rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have pj : (2 : ℝ) ^ (l + j) = 2 ^ l * 2 ^ j := zpow_add₀ two_ne_zero l j
    have hPowEq_473 : (2 : ℝ) ^ (l + j + 5) = 32 * (2 ^ l * 2 ^ j) := by
      rw [zpow_add₀ two_ne_zero, pj]; norm_num; ring
    have hAuxBnd : ‖(σ - a) - (σ - b)‖ = ‖a - b‖ := by
      rw [show (σ - a) - (σ - b) = b - a by ring, norm_sub_rev]
    have hMatrixCondEq_2 : ‖(σ - b) - (σ - a)‖ = ‖a - b‖ := by rw [show (σ - b) - (σ - a) = a - b by ring]
    have powBoundAux_14 : ‖a * c - b * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul]
    have hNBound_12 : ‖b * c - a * c‖ = ‖a - b‖ * ‖c‖ := by rw [← sub_mul, norm_mul, norm_sub_rev]
    have r₁ : 2 * (2 : ℝ) ^ l < ‖a - b‖ := hlowAux
    have r₂ : ‖a - b‖ + (2 : ℝ) ^ l ≤ 2 ^ (l + 5) := by rw [p₅]; linarith
    have r₃ : 2 * (2 : ℝ) ^ (l + j) < ‖a - b‖ * ‖c‖ := by
      rw [pj]; nlinarith [mul_le_mul_of_nonneg_left hcj hd.le]
    have r₄ : ‖a - b‖ * ‖c‖ + (2 : ℝ) ^ (l + j) ≤ 2 ^ (l + j + 5) := by
      rw [pj, hPowEq_473]
      have : ‖a - b‖ * ‖c‖ ≤ 4 * 2 ^ l * ‖c‖ := mul_le_mul_of_nonneg_right hupAux hc0.le
      nlinarith
    have hA := sumBound_132 hMulEqMulNonneg_16 (x := σ - a) (x' := σ - b) (hAuxBnd ▸ r₁) (hAuxBnd ▸ r₂)
    have hA' := sumBound_132 hMulEqMulNonneg_16 (x := σ - b) (x' := σ - a) (hMatrixCondEq_2 ▸ r₁) (hMatrixCondEq_2 ▸ r₂)
    have hB := sumBound_132 hMulEqMulNonneg_24 (x := a * c) (x' := b * c) (powBoundAux_14 ▸ r₃) (powBoundAux_14 ▸ r₄)
    have hB' := sumBound_132 hMulEqMulNonneg_24 (x := b * c) (x' := a * c) (hNBound_12 ▸ r₃) (hNBound_12 ▸ r₄)
    have hSumStrictBound : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - a)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - a * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact hUnivGtGood ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have typeB : (1 - θ) * (∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ (l + 5), ν₁ y) <
          ∑ y ∈ X₁ with ‖y - (σ - b)‖ ≤ (2 : ℝ) ^ l, ν₁ y ∨
        (1 - θ) * (∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j + 5), ν₂ y) <
          ∑ y ∈ X₂ with ‖y - b * c‖ ≤ (2 : ℝ) ^ (l + j), ν₂ y := by
      by_contra hcon
      push Not at hcon
      exact hClog_6 ⟨l + j, hcon.2, l, hcon.1, by simp⟩
    have nn : ∀ (X : Finset ℂ) (ν : ℂ → ℝ) (p : ℂ → Prop) [DecidablePred p], (∀ y ∈ X, 0 ≤ ν y) →
        0 ≤ ∑ y ∈ X with p y, ν y := fun X ν p _ h =>
      Finset.sum_nonneg fun y hy => h y (Finset.mem_filter.1 hy).1
    rcases asLtMul hθ hIcoMem (nn _ _ _ hMulEqMulNonneg_16) (nn _ _ _ hMulEqMulNonneg_16) (nn _ _ _ hMulEqMulNonneg_24) (nn _ _ _ hMulEqMulNonneg_24)
      hA (by linarith) hB (by linarith) hSumStrictBound typeB with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₁]
      rw [show k + 5 + -2 = l + 5 by omega]
      exact h
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, ?_⟩)
      simp only [m₂]
      rw [show k + 5 + (j + -2) = l + j + 5 by omega, show k + (j + -2) = l + j by omega]
      exact h
  have c₁ := logBound_686 mono₁ hClog lo₁ hi₁ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  have c₂ := logBound_686 mono₂ hLogEqLogLeLog_3 lo₂ hi₂ (ρ := 2 * θ) (by linarith)
    (L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) (fun k hk => (Finset.mem_filter.1 hk).2.le)
  rw [hLogEq_24] at c₁
  rw [hLogLePow_20] at c₂
  have hcard : (#L : ℝ) ≤ #(L.filter (fun k => m₁ k < 2 * θ * m₁ (k + 5))) +
      #(L.filter (fun k => m₂ k < 2 * θ * m₂ (k + 5))) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [le_div_iff₀ hL]
  nlinarith
end Corollaries.SumProduct
end
end

/- P.M44072 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical
namespace FiniteLaw
variable {Ω α β γ : Type}
/-- 给出 μ.entropyOf X 的等价表达式。 -/ private theorem entropyAsMassSum (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.massOf fun ω' => X ω' = X ω)) := by
  unfold entropyOf
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.massOf fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.massOf fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, massOf, neg_mul]
/-- 证明 μ.entropyOf X = μ.entropyOf Y。 -/ private theorem entropyBySubsum (μ : FiniteLaw Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.entropyOf X = μ.entropyOf Y := by
  rw [entropyAsMassSum, entropyAsMassSum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.massOf fun ω' => X ω' = X ω) = μ.massOf fun ω' => Y ω' = Y ω := by
    unfold massOf; rw [Finset.filter_congr fun ω' hSc4 => h ω hω ω' hSc4]
  rw [this]
/-- 给出 (uniformLaw s).massOf E 的等价表达式。 -/ private theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (uniformLaw s).massOf E = (#(s.filter E) : ℝ) / #s := by
  simp [massOf, uniformLaw, div_eq_mul_inv]
/-- 证明权重非负且总和为一。 -/ private theorem matrixAux_213 {s : Finset Ω} (hs : s.Nonempty) : (uniformLaw s).IsProbability := by
  refine ⟨fun _ => by simp [uniformLaw], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [uniformLaw]; field_simp
/-- 给出有限和的等价表达式。 -/ private theorem logEqNegLog (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (hZImpl : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((uniformLaw s).w ω * Real.log ((uniformLaw s).massOf fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (uniformLaw u).entropyOf Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [entropyAsMassSum, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((uniformLaw s).w ω * Real.log ((uniformLaw s).massOf fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((uniformLaw u).w ω * Real.log ((uniformLaw u).massOf fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hZImpl ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [matrixEqFilter, matrixEqFilter, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [uniformLaw, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl
/-- 给出 (uniformLaw s).entropyOf Z 的等价表达式。 -/ private theorem negMulLogEq_5 [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (ht0Aux : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (hZImpl : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (uniformLaw s).entropyOf Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (uniformLaw t).entropyOf Z + (#(s \ t) / #s : ℝ) * (uniformLaw (s \ t)).entropyOf Z := by
  have h1 := logEqNegLog s t Z ht ht0Aux hZImpl
  have h2 := logEqNegLog s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' hSc4 he => by
    simp only [Finset.mem_sdiff, hω, hSc4, true_and]; exact not_congr (hZImpl ω hω ω' hSc4 he))
  rw [entropyAsMassSum]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring
/-- 证明含条件熵的等式。 -/ private theorem addEq_652 [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (ht0Aux : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (uniformLaw s).condEntropy X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (uniformLaw t).condEntropy X Y + (#(s \ t) / #s : ℝ) * (uniformLaw (s \ t)).condEntropy X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold condEntropy
  rw [negMulLogEq_5 s t _ ht ht0Aux hu0 d1, negMulLogEq_5 s t _ ht ht0Aux hu0 d2]
  have e1 : (uniformLaw t).entropyOf (fun ω => (X ω, (Y ω, ω ∈ t))) = (uniformLaw t).entropyOf (fun ω => (X ω, Y ω)) :=
    entropyBySubsum _ fun ω hω ω' hSc4 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hSc4
      simp [Prod.ext_iff, h1, h2]
  have e2 : (uniformLaw t).entropyOf (fun ω => (Y ω, ω ∈ t)) = (uniformLaw t).entropyOf Y :=
    entropyBySubsum _ fun ω hω ω' hSc4 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := hSc4
      simp [Prod.ext_iff, h1, h2]
  have e3A : (uniformLaw (s \ t)).entropyOf (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (uniformLaw (s \ t)).entropyOf (fun ω => (X ω, Y ω)) :=
    entropyBySubsum _ fun ω hω ω' hSc4 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hSc4).2
      simp [Prod.ext_iff, h1, h2]
  have e4 : (uniformLaw (s \ t)).entropyOf (fun ω => (Y ω, ω ∈ t)) = (uniformLaw (s \ t)).entropyOf Y :=
    entropyBySubsum _ fun ω hω ω' hSc4 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 hSc4).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, e3A, e4]; ring
/-- 估计 μ.condEntropy X Y 的上界。 -/ private theorem logBound_589 (hE : EntropyRules) (μ : FiniteLaw Ω) (hμ : μ.IsProbability)
    (hNeA : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.condEntropy X Y ≤ Real.log 2 + μ.condEntropy X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have hMulMemAdjoin : μ.condEntropy (fun ω => (X ω, b ω)) Y = μ.condEntropy (fun ω => (b ω, X ω)) Y := by
    unfold condEntropy
    rw [entropyBySubsum μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.entropyOf b ≤ Real.log 2 := h2.trans (by
    have hp := (hNeA.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [hMulMemAdjoin, hB] at hA
  linarith
/-- 给出 card ((s ×ˢ t).filter p) 的等价表达式。 -/ private theorem filterEq_12 (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]
end FiniteLaw
namespace RefinementState
variable {K : Type} [Field K] [NumberField K]
/-- 规定所列各项矩阵条件。 -/ private def IteratedDerivatives (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : RefinementState K) (L : Finset (RefinementState K)) : Prop :=
  (∀ τ ∈ L, τ.IsAdmissible P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.TerminalState P A B C ε κ R₀ ∨ τ.SizesCond P ∨ τ.FilterSubmatrixCond B C R₀)) ∧
    (L : Set (RefinementState K)).PairwiseDisjoint RefinementState.A' ∧ L.biUnion RefinementState.A' = σ.A'
/-- 用有限和定义 logAux_132。 -/ private def logAux_132 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : RefinementState K)
    (L : Finset (RefinementState K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.sumProductEntropy P B C
/-- 用整数阶数定义 bound。 -/ private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (signedOrder t.1 (t.2.2 - t.2.1)).toNat : ℕ)
/-- 用和定义 mvPLeCard。 -/ private def mvPLeCard (C : Finset K) (σ : RefinementState K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)
/-- 取值为 ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat。 -/ private def boundToNat (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : RefinementState K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat
/-- 证明 σ.remainingEntropy P B C 非负。 -/ private theorem valueNonneg_355 (hE : EntropyRules) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : RefinementState K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.remainingEntropy P B C := by
  have hμ : (σ.tripleLaw B C).IsProbability := FiniteLaw.matrixAux_213 (hA.product (hB.product hC))
  unfold remainingEntropy
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1
/-- 证明所列各项导数条件。 -/ private theorem logEq_198 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : RefinementState K) (hvAux : σ.IsAdmissible P A C) (hk : σ.TerminalState P A B C ε κ R₀ ∨ σ.SizesCond P ∨ σ.FilterSubmatrixCond B C R₀) :
    IteratedDerivatives P A B C ε κ R₀ σ {σ} ∧ logAux_132 P B C σ {σ} = σ.sumProductEntropy P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨hvAux, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast hvAux.2.1.card_pos
    simp [logAux_132, this.ne']
/-- 证明所列各项导数条件。 -/ private theorem logEq_194 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : RefinementState K) (L : Finset (RefinementState K)) (hL : IteratedDerivatives P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    IteratedDerivatives P A B C ε κ R₀ σ L ∧ logAux_132 P B C σ L = logAux_132 P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨rkId2, pderivGt, zMod_10, matrixZModEqEval_2⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [logAux_132, hA]⟩
  obtain ⟨a1, a2, a3, a4A, ackBd2, ackBd3⟩ := h1 τ' hτ'
  exact ⟨a1, rkId2.trans a2, a3.trans pderivGt, a4A.trans zMod_10, ackBd2.trans matrixZModEqEval_2, ackBd3⟩
/-- 证明所列各项导数条件。 -/ private theorem logEq_227 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : RefinementState K) (L₁ L₂ : Finset (RefinementState K)) (h1 : IteratedDerivatives P A B C ε κ R₀ τ₁ L₁)
    (h2 : IteratedDerivatives P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (hr2Aux : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    IteratedDerivatives P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ logAux_132 P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * logAux_132 P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * logAux_132 P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1A, b2A, b3A⟩ := h2
  have hsub1Impl : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem RefinementState.A' hτ
  have hsub2 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← b3A]; exact Finset.subset_biUnion_of_mem RefinementState.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (hsub1Impl τ h₁ hx) (hsub2 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, c3A, ofNatH, ofNat2, dvdRflAlg⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, c3A.trans hr1.2.1, ofNatH.trans hr1.2.2.1, ofNat2.trans hr1.2.2.2, dvdRflAlg⟩
    · obtain ⟨c1, c2, c3A, ofNatH, ofNat2, dvdRflAlg⟩ := b1A τ hτ
      exact ⟨c1, hr2Aux.1.trans c2, c3A.trans hr2Aux.2.1, ofNatH.trans hr2Aux.2.2.1, ofNat2.trans hr2Aux.2.2.2, dvdRflAlg⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, b2A, fun τ hτ τ' hτ' _ => hd.mono (hsub1Impl τ hτ) (hsub2 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, b3A, hu]
  · have h1Impl : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold logAux_132
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp
/-- 证明 σ.n q ≤ bound P A。 -/ private theorem lamBound_9 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : RefinementState K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.SizesCond P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [localBalls, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ signedOrder q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (signedOrder t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : signedOrder q (a' - a) ≤ bound P A :=
      calc signedOrder q (a' - a) ≤ ((signedOrder q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega
/-- 证明 μ.condEntropy X Y = μ.condEntropy X Y'。 -/ private theorem unfoldMatrixEq_5 {Ω α β β' : Type} (μ : FiniteLaw Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.condEntropy X Y = μ.condEntropy X Y' := by
  unfold FiniteLaw.condEntropy
  rw [FiniteLaw.entropyBySubsum μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' hSc4 => by
      simp only [Prod.mk.injEq, h ω hω ω' hSc4], FiniteLaw.entropyBySubsum μ h]
/-- 给出 τ.remainingEntropy P B C 的等价表达式。 -/ private theorem filterUpwardsAux_3 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : RefinementState K)
    (hA : τ.A' = σ.A') (hres : localBalls P τ.n = localBalls P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.remainingEntropy P B C = σ.remainingEntropy P B C := by
  have hPowEqMatrix : τ.tripleLaw B C = σ.tripleLaw B C := by unfold RefinementState.tripleLaw; rw [hA]
  have hs : ∀ ω ∈ (σ.tripleLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [RefinementState.tripleLaw, FiniteLaw.uniformLaw] using hω
  have t3A : (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hSc4 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' hSc4).1 _ (hs ω hω).1
  have univPiFinset : (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hSc4 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' hSc4).2.2 _ (hs ω hω).2.2
  have ltOfLeOfNeSubAddCancel : (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    unfoldMatrixEq_5 _ _ fun ω hω ω' hSc4 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' hSc4).1, (hs ω' hSc4).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold remainingEntropy
  rw [hPowEqMatrix, hres, t3A, univPiFinset, ltOfLeOfNeSubAddCancel]
/-- 证明条件 Lex。 -/ private theorem lexStrictBd (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : RefinementState K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.remainingEntropy P B C < σ.remainingEntropy P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', mvPLeCard C τ, boundToNat P A τ)
      (#σ.A', mvPLeCard C σ, boundToNat P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have s3A : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have c3A := Finset.card_le_card s3A
  have hplAux : mvPLeCard C τ ≤ mvPLeCard C σ := by unfold mvPLeCard; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → boundToNat P A τ < boundToNat P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le hplAux with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with hLam8 | ⟨q, hq, hupAux⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : localBalls P τ.n = localBalls P σ.n := by
      funext x q
      unfold localBalls
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold mvPLeCard at heq
    have E1Impl := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have SpecialClosureComplexity := Finset.eq_of_subset_of_card_le s3A (by omega)
    refine absurd (filterUpwardsAux_3 P B C σ τ hA hres ?_ ?_ ?_) hLam8.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← E1Impl] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← SpecialClosureComplexity] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [hupAux, Function.update_self]; omega⟩
/-- 证明关于 isAdmissibleHa 的条件。 -/ private theorem isAdmissibleHa (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : RefinementState K)
    (hvAux : σ.IsAdmissible P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : RefinementState K).IsAdmissible P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := hvAux
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩
/-- 证明条件 σ.FilterSubmatrixCond B C R₀。 -/ private theorem unfoldMatrix_8 (B C : Finset K) (R₀ : ℕ) (σ : RefinementState K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀)) : σ.FilterSubmatrixCond B C R₀ := by
  unfold FilterSubmatrixCond
  rw [FiniteLaw.filterEq_12, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h
/-- 证明关于矩阵的条件。 -/ private theorem unfoldMatrixMemFilter_2 (B C : Finset K) (R₀ : ℕ) (σ : RefinementState K) :
    ({ σ with A' := σ.thinFactors B C R₀ } : RefinementState K).FilterSubmatrixCond B C R₀ := by
  refine unfoldMatrix_8 B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩
/-- 证明条件 σ.FilterSubmatrixCond B C R₀。 -/ private theorem unfoldMatrixMemFilter (B C : Finset K) (R₀ : ℕ) (σ : RefinementState K) (h : σ.A' ⊆ σ.thinFactors B C R₀) :
    σ.FilterSubmatrixCond B C R₀ :=
  unfoldMatrix_8 B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2
/-- 证明所列各项条件熵条件。 -/ private theorem logBound_677 (hE : EntropyRules) {α β : Type} (B C : Finset K) (σ : RefinementState K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hR0Aux : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.tripleLaw B C).condEntropy X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (FiniteLaw.uniformLaw (D ×ˢ B ×ˢ C)).condEntropy X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (FiniteLaw.uniformLaw ((σ.A' \ D) ×ˢ B ×ˢ C)).condEntropy X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (FiniteLaw.uniformLaw ((σ.A' \ D) ×ˢ B ×ˢ C)).condEntropy X Y ≤
        (σ.tripleLaw B C).condEntropy X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have ht0Aux : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact hR0Aux.product (hB.product hC)
  have hA0Aux : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hC0Aux : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have hspImpl := FiniteLaw.matrixAux_213 (ht0Aux.mono ht)
  have split := FiniteLaw.addEq_652 _ _ X Y ht ht0Aux hu0
  rw [p1, p2, hs] at split
  have h1 := FiniteLaw.logBound_589 hE _ hspImpl (ht0Aux.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (FiniteLaw.uniformLaw (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) hspImpl).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (FiniteLaw.uniformLaw (D ×ˢ B ×ˢ C)) X Y X (FiniteLaw.matrixAux_213 ht0Aux)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (FiniteLaw.uniformLaw (σ.A' ×ˢ B ×ˢ C)).condEntropy X Y ≤ _ ∧ _ ≤ (FiniteLaw.uniformLaw (σ.A' ×ˢ B ×ˢ C)).condEntropy X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩
/-- 证明所列各项对数条件。 -/ private theorem leSupRightLeRflLe (hE : EntropyRules) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : RefinementState K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (hR0Aux : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.sumProductEntropy P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : RefinementState K).sumProductEntropy P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : RefinementState K).sumProductEntropy P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : RefinementState K).remainingEntropy P B C ≤ σ.remainingEntropy P B C := by
  obtain ⟨a1, -⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1))
  obtain ⟨a2, -⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, b1A⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1)
  obtain ⟨-, b2A⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1)
  obtain ⟨-, b3A⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, b4A⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, ptLePow⟩ := logBound_677 hE B C σ D hD hD0 hR0Aux hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [sumProductEntropy, tripleLaw] at *; linarith
  · simp only [remainingEntropy, tripleLaw, mul_add] at *; linarith
end RefinementState
open RefinementState in
/-- 选取满足所列不等式的 L。 -/ private theorem logBound_692 (hE : EntropyRules) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : RefinementState K) (hvAux : σ.IsAdmissible P A C) :
    ∃ L, IteratedDerivatives P A B C ε κ R₀ σ L ∧
      σ.sumProductEntropy P B C - ε * σ.remainingEntropy P B C - 4 * Real.log 2 / κ ≤ logAux_132 P B C σ L := by
  induction σ using (InvImage.wf (fun σ : RefinementState K => (#σ.A', mvPLeCard C σ, boundToNat P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.TerminalState P A B C ε κ R₀ ∨ σ.SizesCond P ∨ σ.FilterSubmatrixCond B C R₀
  · obtain ⟨h1, h2⟩ := logEq_198 P A B C ε κ R₀ σ hvAux hk
    refine ⟨{σ}, h1, ?_⟩
    have := valueNonneg_355 hE P σ hvAux.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, hdAux, hXD⟩ : ¬ σ.TerminalState P A B C ε κ R₀ ∧ ¬ σ.SizesCond P ∧ ¬ σ.FilterSubmatrixCond B C R₀ := by tauto
  have hle := lamBound_9 P A σ hvAux.1 hdAux
  have pair27 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ localBalls P σ.n a = localBalls P σ.n a' := by
    by_contra h
    push Not at h
    exact hdAux fun a ha a' ha' he => by_contra fun hNeA => h a ha a' ha' hNeA he
  by_cases absoluteValueAux_14 : ∃ τ₁ τ₂, ImprovingSplit P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, hv2Aux, hd, hu, hr⟩, hl, hp⟩ := absoluteValueAux_14
    have hr1 := hr τ₁ (by simp)
    have hr2Aux := hr τ₂ (by simp)
    have algMap146 : (0 : ℝ) < #σ.A' := by exact_mod_cast hvAux.2.1.card_pos
    rcases hv2Aux with h2Aux_5 | hv2Aux
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h2Aux_5, Finset.union_empty]
      have hlt := lexStrictBd P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [weightedMean, hA1, h2Aux_5, algMap146.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := logEq_194    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [weightedMean, hA1, h2Aux_5, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self algMap146.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := hv2Aux.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have hs2Aux : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card hs2Aux)) hv2Aux
      obtain ⟨h, hsum⟩ := logEq_227 P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 hr2Aux hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have hInrMembership : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq algMap146.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold weightedMean at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have hUnivGtGood : κ / 2 * #σ.A' ≤ #(σ.thinFactors B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨hvAux, pair27, h, fun τ₁ τ₂ hc => absoluteValueAux_14 ⟨τ₁, τ₂, hc⟩⟩
    have algMap146 : (0 : ℝ) < #σ.A' := by exact_mod_cast hvAux.2.1.card_pos
    have hDsub : σ.thinFactors B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.thinFactors B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.thinFactors B C R₀) := lt_of_lt_of_le (by positivity) hUnivGtGood
      exact_mod_cast this
    have hR0Aux : (σ.A' \ σ.thinFactors B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (unfoldMatrixMemFilter B C R₀ σ h)
    have rationalAux_3 := isAdmissibleHa P A C σ hvAux _ hDsub hD0
    have aevalPderiv_4 := isAdmissibleHa P A C σ hvAux _ Finset.sdiff_subset hR0Aux
    obtain ⟨RangeBoundLieSubalgebraCond, indepAux_39, hMultiplicityEqBy⟩ := ih { σ with A' := σ.A' \ σ.thinFactors B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset hDsub hD0))) aevalPderiv_4
    obtain ⟨hs1, hs2Aux⟩ := logEq_198 P A B C ε κ R₀ _ rationalAux_3 (Or.inr (Or.inr (unfoldMatrixMemFilter_2 B C R₀ σ)))
    obtain ⟨h, hsum⟩ := logEq_227 P A B C ε κ R₀ σ _ _ _ RangeBoundLieSubalgebraCond hs1 indepAux_39
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hDsub) hD0 hR0Aux
    refine ⟨_, h, ?_⟩
    rw [hsum, hs2Aux]
    obtain ⟨hc1, hc2Aux⟩ := leSupRightLeRflLe hE P B C σ _ hDsub hD0 hR0Aux hB hC
    have hValueEqZero_17 : (0 : ℝ) ≤ #(σ.A' \ σ.thinFactors B C R₀) / #σ.A' := by positivity
    have hInrMembership : (#(σ.thinFactors B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.thinFactors B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq algMap146.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card hDsub]
    have hpD : κ / 2 ≤ (#(σ.thinFactors B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ algMap146]; exact hUnivGtGood
    have hMulLeNonnegLeft2 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.thinFactors B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpD (by positivity)
    have hValueNonnegEq_19 := valueNonneg_355 hE P ({ σ with A' := σ.A' \ σ.thinFactors B C R₀ } : RefinementState K) hR0Aux hB hC
    nlinarith [mul_le_mul_of_nonneg_left hMultiplicityEqBy hValueEqZero_17, mul_le_mul_of_nonneg_left hc2Aux hε.le]
/-- 证明条件 NumFieldHeightOneSpectrum_76。 -/ theorem logBound_194 : NumFieldHeightOneSpectrum_76 := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ hvAux
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := logBound_692 hE ε κ R₀ P A B C hε hκ hB hC σ₀ hvAux
  exact ⟨L, h1, h2, h3, h4⟩
end Corollaries.SumProduct
end
end

/- P.M26826 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset IsDedekindDomain NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 分类得 n ≤ signedOrder q (x - z)。 -/ private lemma nLeValEq {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ signedOrder q (x - y)) (h₂ : n ≤ signedOrder q (y - z)) : n ≤ signedOrder q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have hSubNeSubNeZero_5 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have hvAux : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold signedOrder at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (hvAux _ hSubNeSubNeZero_5) (hvAux _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (hvAux _ hSubNeSubNeZero_5) (hvAux _ hyz)).2 h
    omega
/-- 证明 localBalls P n x q ⊆ localBalls P n x' q。 -/ private lemma unfoldInrSubset {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ signedOrder q (x - x') ∧ n q ≤ signedOrder q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    localBalls P n x q ⊆ localBalls P n x' q := by
  unfold localBalls
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (nLeValEq hyx hy (h q).1)
  · exact subset_rfl
/-- 逐点证明 localBalls P n x = localBalls P n x'。 -/ private lemma antisymmEq {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ signedOrder q (x - x') ∧ n q ≤ signedOrder q (x' - x)) : localBalls P n x = localBalls P n x' :=
  funext fun q => (unfoldInrSubset h q).antisymm (unfoldInrSubset (fun q => (h q).symm) q)
/-- 证明两侧 localBalls 的值相同。 -/ private lemma valuationEqEq_96 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    localBalls P (fun q => -∑ p ∈ A ×ˢ A, |signedOrder q (p.1 - p.2)|) a =
      localBalls P (fun q => -∑ p ∈ A ×ˢ A, |signedOrder q (p.1 - p.2)|) a' := by
  refine antisymmEq fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |signedOrder q (p.1 - p.2)| ≤ signedOrder q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |signedOrder q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩
/-- 证明关于 rangeEqIsAdmissible 的条件。 -/ private lemma rangeEqIsAdmissible (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (setoidAux_21 : Setoid K) : (RefinementState.range5 A n₀ setoidAux_21).IsAdmissible P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => setoidAux_21.iseqv.refl c⟩
/-- 证明条件 CountNumFieldCond。 -/ theorem hstartHdisj : CountNumFieldCond := by
  intro hstartAux hstartAux_2 boundsAux η κ R₀ K _ _ P A B C N setoidAux_21 hη hOneBd22 hκ hCardBd13 hR₀ hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl hP _
    hLogLePow_15 hLogBound_38 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, hPowLeJ_5⟩ := hstartAux_2 hstartAux (η / 70) κ R₀ K P A B C
    (RefinementState.range5 A (fun q => -∑ p ∈ A ×ˢ A, |signedOrder q (p.1 - p.2)|) setoidAux_21) (by positivity) hκ hCardBd13 hB hC hP
    (rangeEqIsAdmissible P A C hA _ setoidAux_21)
  by_contra hno
  push Not at hno
  exact boundsAux hstartAux η κ R₀ K P A B C N _ setoidAux_21 L hη hOneBd22 hκ hCardBd13 hR₀ hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl hLogLePow_15 hLogBound_38
    hstart hAB hAC (fun a ha a' ha' => valuationEqEq_96 P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover hPowLeJ_5
end Corollaries.SumProduct
end
end

end
