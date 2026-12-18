import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates3
import Conjectures.Goldbach.AlreadManyFold.DegreeOneCharPStep2
import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates4
import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates5
import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates6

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

/-! 从和集与积集的基数界提取局部赋值信息。选择控制赋值偏差的中心与尺度。估计在有限位上商接近一的点对所占的比例。 -/

/- P.M14653 -/
section
noncomputable section
namespace Corollaries.SumProduct.LeAbsFxyTheory
open Finset Real NumberField IsDedekindDomain SubringOrderCond MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical
section Laws
variable {Ω α β γ : Type}
/-- 化简左端为 μ.entropyOf X。 -/ private lemma unfoldMatrixGt_2 (μ : FiniteLaw Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.entropyOf (fun ω => f (X ω)) = μ.entropyOf X := by
  unfold FiniteLaw.entropyOf
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [FiniteLaw.massOf, hf.eq_iff]
/-- 证明两侧 condEntropy 的值相同。 -/ private lemma unfoldMatrixGt (μ : FiniteLaw Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.condEntropy (fun ω => (Z ω, X ω)) Y = μ.condEntropy (fun ω => (X ω, Z ω)) Y := by
  unfold FiniteLaw.condEntropy
  congr 1
  have h := unfoldMatrixGt_2 μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h
/-- 证明 μ.condEntropy X W ≤ μ.condEntropy Y W。 -/ private lemma corollariesSumProductLe (hE : EntropyRules) (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.Determines (fun ω => (W ω, Y ω)) X) : μ.condEntropy X W ≤ μ.condEntropy Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := unfoldMatrixGt μ X Y W
  linarith
/-- 以 μ.condEntropy Z Y 作为条件熵的上界。 -/ private lemma subBound_49 (hE : EntropyRules) (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hZImpl : μ.Determines (fun ω => (Y ω, X ω)) Z)
    (hY : μ.Determines (fun ω => (Y ω, Z ω)) Y') : μ.condEntropy X Y - μ.condEntropy X Y' ≤ μ.condEntropy Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 hZImpl
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := unfoldMatrixGt μ X Z Y
  linarith
/-- 估计条件熵的上界。 -/ private lemma subBound_36 (hE : EntropyRules) (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.Determines Y' (fun ω => (Y ω, Z ω))) :
    μ.condEntropy Z Y - μ.condEntropy Z (fun ω => (Y ω, X ω)) ≤ μ.condEntropy X Y - μ.condEntropy X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := unfoldMatrixGt μ X Z Y
  linarith
/-- 证明权重非负且总和为一。 -/ private lemma matrixAux_213 (s : Finset Ω) (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteLaw.uniformLaw], ?_⟩
  simp only [FiniteLaw.uniformLaw, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp
end Laws
variable {K : Type} [Field K] [NumberField K]
/-- 取值为 3 + Real.log (2 + 3 * K₁)。 -/ def logAux_77 (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)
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
/-- 证明给定的条件熵界。 -/ private lemma quotientLeLog (hE : EntropyRules) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muAux : (0 : K) ∉ C) (hst : σ.TerminalState P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hscAux : σ.SeparatedAt B C q Δ m K₁ κ₁) :
    (σ.tripleLaw B C).condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logAux_77 K₁ + 2 * logAux_77 K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hAdjoinEq_2, hMu_3, hMu_5, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, hm, hexpAux, -⟩ := hscAux
  have hμ : (σ.tripleLaw B C).IsProbability := matrixAux_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.tripleLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [RefinementState.tripleLaw, FiniteLaw.uniformLaw, Finset.mem_product] using hω
  let integerAux_28 : K × K → ℤ × Set K := fun p =>
    (exLogCard q m Δ p.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ exLogCard q m Δ c = exLogCard q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ integerAux_28 p = integerAux_28 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : RefinementState K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : RefinementState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hVal : RefinementState.IsAdmissible P A C τ₁ := by
    refine ⟨hAdjoinEq_2, hMu_3, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hMu_5 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hmuImpl
      refine ⟨iooCarrier_4 a ha a' ha' c hc c' hc' hz hmuImpl.1, ?_⟩
      show (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ c) (a * c)) =
        (exLogCard q m Δ c', addSubgroupAux_21 q (σ.n q + exLogCard q m Δ c') (a' * c'))
      rw [hmuImpl.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨hMu_4 a ha a' ha' c hc h, ?_⟩
      show (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ c) (a * c)) =
        (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => muAux (h0 ▸ hc)
      have h2 := (addSubgroupIff_5 q σ.n a a' hq).1 (congrFun h q)
      have := mulMemAddSubgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((subIff_38 _ _ _ _).2 ?_)
      exact addSubgroupBound q (by linarith [valuationEqBound_2 q m hΔ c]) this
  have hstepA : RefinementState.RefinementPair P A C σ τ₁ τ₂ := by
    refine ⟨hVal, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hMu_3.card_pos.ne'
  have spanUniv_33 : ∀ f : RefinementState K → ℝ, RefinementState.weightedMean σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have absoluteValueAux_14 := hnc τ₁ τ₂
  unfold RefinementState.ImprovingSplit at absoluteValueAux_14
  rw [spanUniv_33, spanUniv_33] at absoluteValueAux_14
  set μ := σ.tripleLaw B C with fractionalIdeal_5
  have hlevel : μ.condEntropy (fun ω => exLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ logAux_77 K₁ := by
    set J : K × K × K → ℤ := fun ω => (signedOrder q ω.2.2 - m ω.2.2) / analyticAtEqEval Δ with hJA
    have hd := valuePos_80 hΔ
    have h1 : μ.condEntropy (fun ω => exLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.condEntropy J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine corollariesSumProductLe hE μ hμ _ _ _ fun ω hω ω' hSc4 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hmcImpl : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' hSc4).2.2 (Quotient.exact h1)
      show m ω.2.2 + analyticAtEqEval Δ * J ω = m ω'.2.2 + analyticAtEqEval Δ * J ω'
      rw [hmcImpl, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory.oneLeTrace μ J hμ
    have hptAux : ∀ ω, |(J ω : ℝ)| ≤ |(signedOrder q ω.2.2 : ℝ) - m ω.2.2| / analyticAtEqEval Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (signedOrder q ω.2.2 - m ω.2.2) (analyticAtEqEval Δ)
      have e2 := Int.emod_nonneg (signedOrder q ω.2.2 - m ω.2.2) hd.ne'
      have e3A := Int.emod_lt_of_pos (signedOrder q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < analyticAtEqEval Δ := by exact_mod_cast hd
      have key : (analyticAtEqEval Δ : ℝ) * |(J ω : ℝ)| ≤ |(signedOrder q ω.2.2 : ℝ) - m ω.2.2| + analyticAtEqEval Δ := by
        have e1' : (analyticAtEqEval Δ : ℝ) * (J ω : ℝ) + ((signedOrder q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) =
            (signedOrder q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have e2' : (0 : ℝ) ≤ ((signedOrder q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) := by exact_mod_cast e2
        have e3' : (((signedOrder q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) : ℝ) < analyticAtEqEval Δ := by exact_mod_cast e3A
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (analyticAtEqEval Δ : ℝ) * (J ω : ℝ) = ((signedOrder q ω.2.2 : ℝ) - m ω.2.2) -
            ((signedOrder q ω.2.2 - m ω.2.2) % analyticAtEqEval Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg e2']
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have hExpEqExpLog : μ.meanOf (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < analyticAtEqEval Δ := by exact_mod_cast hd
      have lamAux_82 : (Δ : ℝ) ≤ 3 * analyticAtEqEval Δ := by
        have : (Δ : ℤ) ≤ 3 * analyticAtEqEval Δ := by unfold analyticAtEqEval; omega
        exact_mod_cast this
      have hle : μ.meanOf (fun ω => |(J ω : ℝ)|) ≤
          μ.meanOf (fun ω => |(signedOrder q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ + 1 := by
        unfold FiniteLaw.meanOf
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(signedOrder q ω.2.2 : ℝ) - m ω.2.2| / analyticAtEqEval Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hptAux ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(signedOrder q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.meanOf (fun ω => |(signedOrder q ω.2.2 : ℝ) - m ω.2.2|) / analyticAtEqEval Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have hE0 : 0 ≤ μ.meanOf (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.meanOf fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold logAux_77
    linarith
  have hLogNonneg_2 : σ.sumProductEntropy P B C - τ₁.sumProductEntropy P B C ≤ logAux_77 K₁ := by
    have hl1Aux : σ.sumProductEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hl2Aux : τ₁.sumProductEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := subBound_49 hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => exLogCard q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show exLogCard q m Δ ω.2.2 = exLogCard q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Aux, h12⟩ := Prod.mk.inj h1
        obtain ⟨hPowEq_174, hValueEqZero_38⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact hValueEqZero_38, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [h11Aux, hPowEq_174, Quotient.sound (s := mu') hr])
    have powBoundLeTrans := (hE μ (fun ω => exLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, memComplSingletonIff_2⟩ := Prod.mk.inj h2
        exact memComplSingletonIff_2)
    rw [hl1Aux, hl2Aux]
    linarith
  have hSphereMem : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logAux_77 K₁ ≤ σ.remainingEntropy P B C - τ₁.remainingEntropy P B C := by
    have hp1 : σ.remainingEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.remainingEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have sgAux2 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have decayLog := subBound_36 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (exLogCard q m Δ ω.2.2,
        addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hr2Aux : integerAux_28 (ω.1, ω.2.2) = integerAux_28 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), integerAux_28 (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), integerAux_28 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hr2Aux])
    have liftExistsNatGe : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.condEntropy (fun ω => exLogCard q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : exLogCard q m Δ ω.2.2 = exLogCard q m Δ ω'.2.2 := h2
        have hValEq_11 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (exLogCard q m Δ ω'.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', hValEq_11]
    have impLieMem := (hE μ (fun ω => exLogCard q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' hSc4 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (hMu_5 _ (hsupp ω hω).1 _ (hsupp ω' hSc4).1 _ (hsupp ω hω).2.2 _ (hsupp ω' hSc4).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ logAux_77 K₁ := by
    unfold logAux_77
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have hLogEqDivNonneg_2 : 0 ≤ logAux_77 K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.remainingEntropy P B C < σ.remainingEntropy P B C
  · have hc : ¬ (σ.sumProductEntropy P B C - τ₁.sumProductEntropy P B C ≤ ε * (σ.remainingEntropy P B C - τ₁.remainingEntropy P B C)) :=
      fun h => absoluteValueAux_14 ⟨hstepA, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hSphereMem hε.le
    have h2 : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logAux_77 K₁ < logAux_77 K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * logAux_77 K₁ / ε = 2 * (logAux_77 K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * logAux_77 K₁ / ε = 2 * (logAux_77 K₁ / ε) := by ring
    linarith
/-- 取值为 logAux_77 K₁ + 2 * logAux_77 K₁ / ε。 -/ def logAux_115 (ε K₁ : ℝ) : ℝ := logAux_77 K₁ + 2 * logAux_77 K₁ / ε
/-- 用指数函数定义 expLog_6。 -/ def expLog_6 (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * logAux_115 ε K₁ / κ₁)
section BlockCopies
variable {Ω γ : Type}
/-- 化简左端为 (μ.fiberPairLaw W).massOf E。 -/ private lemma swapEq_16 (μ : FiniteLaw Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.fiberPairLaw W).massOf (fun x => E x.swap) = (μ.fiberPairLaw W).massOf E := by
  unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]
/-- 证明权重非负且总和为一。 -/ private lemma unfoldMatrix_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.fiberPairLaw W).IsProbability := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold FiniteLaw.fiberPairLaw
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ (fun _ => True)
    simp only [FiniteLaw.massOf] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]
/-- 以 μ.massOf E + μ.massOf F 作为事件权重的上界。 -/ private lemma addBound_549 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E F : Ω → Prop) :
    μ.massOf (fun ω => E ω ∨ F ω) ≤ μ.massOf E + μ.massOf F := by
  simp only [FiniteLaw.massOf, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all
end BlockCopies
/-- 选取满足所列不等式的 x₀。 -/ theorem expLogLeFilter (hE : EntropyRules) (hC' : MatrixExpCond_4) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K}
    (hB : B.Nonempty) (hC : C.Nonempty) (muAux : (0 : K) ∉ C) (hst : σ.TerminalState P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (hscAux : σ.SeparatedAt B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, expLog_6 ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => addSubgroupAux_21 q (σ.n q + lift Δ) a = x₀ (localBalls P σ.n a)) := by
  have hK₃ := quotientLeLog hE hε hK₁ hB hC muAux hst hq hscAux
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, hMu_3, -, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, -, -, hMu_6⟩ := hscAux
  set μ := σ.tripleLaw B C with fractionalIdeal_5
  have hμ : μ.IsProbability := matrixAux_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [fractionalIdeal_5, RefinementState.tripleLaw, FiniteLaw.uniformLaw, Finset.mem_product] using hω
  set ν := μ.fiberPairLaw σ.labeledProduct with hMaxSqrtEq
  have hν : ν.IsProbability := unfoldMatrix_2 μ hμ σ.labeledProduct
  have hFinitePlaceEq_10 : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.labeledProduct x.1 = σ.labeledProduct x.2 := fun x hx => by
    simp only [hMaxSqrtEq, FiniteLaw.fiberPairLaw, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set AddSubgroupMatrixWIdentityData : K × K × K → ℤ × Set K := fun ω =>
    (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) with supportAux_11
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (localBalls P σ.n x.1.1, x.1.2.2) with hV
  have hNormLeX : ν.condEntropy (fun x => AddSubgroupMatrixWIdentityData x.2) V ≤ logAux_115 ε K₁ := by
    have h1 : ν.condEntropy (fun x => AddSubgroupMatrixWIdentityData x.2) V ≤ ν.condEntropy (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := hFinitePlaceEq_10 x hx
        obtain ⟨hy1, hy2, hyw⟩ := hFinitePlaceEq_10 y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [RefinementState.labeledProduct, Prod.mk.injEq, Quotient.eq] at hxw
          exact iooCarrier_4 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have xEqZero : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [RefinementState.labeledProduct, Prod.mk.injEq, Quotient.eq] at hyw
          exact iooCarrier_4 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact hMu_4 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy xEqZero)))
    have h2 : ν.condEntropy (fun x => AddSubgroupMatrixWIdentityData x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.condEntropy AddSubgroupMatrixWIdentityData (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_5 μ σ.labeledProduct hμ (fun ω => E (AddSubgroupMatrixWIdentityData ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set submonoidAux : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ signedOrder q x.2.2.2 - signedOrder q x.1.2.2 with hG1Aux
  have hG1Aux : κ₁ / 2 ≤ ν.massOf submonoidAux := by
    have h1 : ν.massOf (fun p => (Δ : ℤ) ≤ |signedOrder q p.1.2.2 - signedOrder q p.2.2.2|) ≤
        ν.massOf (fun x => submonoidAux x.swap) + ν.massOf submonoidAux := by
      refine le_trans (IseqvProductTheory.unfoldMatrixLe_3 ν hν.1 fun x _ hx => ?_) (addBound_549 ν hν _ _)
      show (Δ : ℤ) ≤ signedOrder q x.1.2.2 - signedOrder q x.2.2.2 ∨ (Δ : ℤ) ≤ signedOrder q x.2.2.2 - signedOrder q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [swapEq_16] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => AddSubgroupMatrixWIdentityData x.2) V submonoidAux (logAux_115 ε K₁) (κ₁ / 2) hν (by positivity) hNormLeX hG1Aux
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    addSubgroupAux_21 q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have hdec : ∀ x ∈ ν.supp, submonoidAux x → AddSubgroupMatrixWIdentityData x.2 = τ (V x) →
      addSubgroupAux_21 q (σ.n q + lift Δ) x.1.1 = x₀' (localBalls P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := hFinitePlaceEq_10 x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => muAux (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [RefinementState.labeledProduct, Prod.mk.injEq] at hxw
      exact hxw.1
    have hMulEq_12 : (τ (V x)).2 = addSubgroupAux_21 q (σ.n q + exLogCard q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have hNeA : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [hMulEq_12]; simp [addSubgroupAux_21]⟩
    have hs := Classical.epsilon_spec hNeA
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with hsdef
    rw [hMulEq_12] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ addSubgroupAux_16 q (σ.n q + exLogCard q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := mulMemAddSubgroup q hs' (inv_ne_zero hc0)
    rw [orderEq] at hm1
    have hlv := valuationEqLtAdd q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ addSubgroupAux_16 q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine addSubgroupBound q ?_ hm1
      have hg' : (Δ : ℤ) ≤ signedOrder q x.2.2.2 - signedOrder q x.1.2.2 := hg
      unfold lift
      omega
    show addSubgroupAux_21 q (σ.n q + lift Δ) x.1.1 = addSubgroupAux_21 q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [subIff_38]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have hSmoothHypersurfacesEqIdx : expLog_6 ε κ₁ K₁ ≤
      μ.massOf (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.1 = x₀' (localBalls P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * logAux_115 ε K₁ / (κ₁ / 2)) = expLog_6 ε κ₁ K₁ := by
      unfold expLog_6
      rw [show -2 * logAux_115 ε K₁ / (κ₁ / 2) = -4 * logAux_115 ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← SndSwapFstSwapTheory.unfoldMatrixGt_3 μ σ.labeledProduct hμ]
    exact hτ.trans (IseqvProductTheory.unfoldMatrixLe_3 ν hν.1 fun x hx h => hdec x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => addSubgroupAux_21 q (σ.n q + lift Δ) a = x₀' (localBalls P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have hcountA : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      addSubgroupAux_21 q (σ.n q + lift Δ) ω.1 = x₀' (localBalls P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if addSubgroupAux_21 q (σ.n q + lift Δ) a = x₀' (localBalls P σ.n a, c) then 1 else 0) =
        (#B) * ∑ c ∈ C, if addSubgroupAux_21 q (σ.n q + lift Δ) a = x₀' (localBalls P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hIsProbabilityMeasureEqUnfold : μ.massOf (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.1 = x₀' (localBalls P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [fractionalIdeal_5, RefinementState.tripleLaw, SndSwapFstSwapTheory.matrixEqFilter, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) hcountA using 2
    · ring_nf
    · push_cast; ring_nf
  have hHAEq : (0 : ℝ) < #σ.A' := by exact_mod_cast hMu_3.card_pos
  have hcardB : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCardEq_11 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := hSmoothHypersurfacesEqIdx.trans (le_of_eq hIsProbabilityMeasureEqUnfold)
  rw [le_div_iff₀ (by positivity)] at h1
  have hMinEqCard : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show expLog_6 ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : expLog_6 ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)
end Corollaries.SumProduct.LeAbsFxyTheory
end
end

/- P.M44150 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical
namespace FiniteLaw
variable {Ω Ω' α β β' γ : Type}
/-- 给出 μ.entropyOf X 的等价表达式。 -/ private lemma suppEq_2 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.massOf fun ω' => X ω' = X ω)) := by
  unfold entropyOf
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.massOf fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.massOf fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
/-- 证明 μ.entropyOf X = μ.entropyOf Y。 -/ private lemma suppEqSumCongrEq (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.Determines X Y)
    (h₂ : μ.Determines Y X) : μ.entropyOf X = μ.entropyOf Y := by
  rw [suppEq_2, suppEq_2]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.massOf fun ω' => X ω' = X ω) = μ.massOf fun ω' => Y ω' = Y ω := by
    unfold massOf
    rw [filter_congr fun ω' hSc4 => ⟨h₁ ω' hSc4 ω hω, h₂ ω' hSc4 ω hω⟩]
  rw [this]
/-- 化简左端为 μ.condEntropy Z W。 -/ private lemma subEq_190 (μ : FiniteLaw Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.Determines (fun ω => (X ω, W ω)) Z) (h₂ : μ.Determines W' fun ω => (W ω, Z ω))
    (h₃ : μ.Determines (fun ω => (W ω, Z ω)) W') : μ.condEntropy X W - μ.condEntropy X W' = μ.condEntropy Z W := by
  unfold condEntropy
  have e₁ : μ.entropyOf (fun ω => (X ω, W ω)) = μ.entropyOf fun ω => (X ω, W ω, Z ω) :=
    suppEqSumCongrEq _ _ _ (fun ω hω ω' hSc4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' hSc4 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.entropyOf (fun ω => (X ω, W' ω)) = μ.entropyOf fun ω => (X ω, W ω, Z ω) :=
    suppEqSumCongrEq _ _ _ (fun ω hω ω' hSc4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' hSc4 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' hSc4 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' hSc4 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.entropyOf W' = μ.entropyOf fun ω => (Z ω, W ω) :=
    suppEqSumCongrEq _ _ _ (fun ω hω ω' hSc4 h => by
        have h' := h₂ ω hω ω' hSc4 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' hSc4 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' hSc4 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring
/-- 证明 μ.massOf E = μ.massOf F。 -/ private lemma unfoldFilterCongrEq (μ : FiniteLaw Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.massOf E = μ.massOf F := by
  unfold massOf
  rw [filter_congr h]
/-- 证明 ∑ x ∈ s, g x = c。 -/ private lemma sumEqC_2 {s : Finset Ω} {v : Ω → ℝ} (hvAux : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, hvAux, one_mul]
/-- 化简左端为 ν.massOf E。 -/ private lemma matrixSumFilterGt (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.productLaw ν).massOf (fun ω => E ω.2) = ν.massOf E := by
  simp only [massOf, FiniteLaw.productLaw, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sumEqC_2 hμ _ _ fun x => by ring
  · simp [hy]
/-- 化简左端为 μ.entropyOf X。 -/ private lemma suppEqMatrixGt_2 (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.productLaw ν).entropyOf (fun ω => X ω.1) = μ.entropyOf X := by
  rw [suppEq_2, suppEq_2]
  have hp : ∀ ω : Ω × Ω', ((μ.productLaw ν).massOf fun ω' => X ω'.1 = X ω.1) = μ.massOf fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [massOf, FiniteLaw.productLaw, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sumEqC_2 hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [FiniteLaw.productLaw, sum_product]
  exact sum_congr rfl fun x _ => sumEqC_2 hν _ _ fun y => by ring
/-- 化简左端为 ν.entropyOf Y。 -/ private lemma suppEqMatrixGt (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.productLaw ν).entropyOf (fun ω => Y ω.2) = ν.entropyOf Y := by
  rw [suppEq_2, suppEq_2]
  have hp : ∀ ω : Ω × Ω', ((μ.productLaw ν).massOf fun ω' => Y ω'.2 = Y ω.2) = ν.massOf fun ω' => Y ω' = Y ω.2 :=
    fun ω => matrixSumFilterGt μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [FiniteLaw.productLaw, sum_product_right]
  exact sum_congr rfl fun y _ => sumEqC_2 hμ _ _ fun x => by ring
/-- 化简左端为 μ.condEntropy X Y。 -/ private lemma corollariesSumProductGt_2 (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.productLaw ν).condEntropy (fun ω => X ω.1) (fun ω => Y ω.1) = μ.condEntropy X Y :=
  congrArg₂ (· - ·) (suppEqMatrixGt_2 μ ν hν fun ω => (X ω, Y ω)) (suppEqMatrixGt_2 μ ν hν Y)
/-- 化简左端为 ν.condEntropy X Y。 -/ private lemma corollariesSumProductGt (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.productLaw ν).condEntropy (fun ω => X ω.2) (fun ω => Y ω.2) = ν.condEntropy X Y :=
  congrArg₂ (· - ·) (suppEqMatrixGt μ ν hμ fun ω => (X ω, Y ω)) (suppEqMatrixGt μ ν hμ Y)
/-- 化简左端为 ν.meanOf g。 -/ private lemma matrixSumProductRightGt (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.productLaw ν).meanOf (fun ω => g ω.2) = ν.meanOf g := by
  simp only [meanOf, FiniteLaw.productLaw, sum_product_right]
  exact sum_congr rfl fun y _ => sumEqC_2 hμ _ _ fun x => by ring
/-- 证明 μ.meanOf g 非负。 -/ private lemma valueNonneg_294 {μ : FiniteLaw Ω} (hμ : μ.IsProbability) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.meanOf g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)
/-- 证明权重非负且总和为一。 -/ private lemma matrixAux_213 {s : Finset Ω} (hs : s.Nonempty) : (uniformLaw s).IsProbability := by
  refine ⟨fun _ => by simp only [uniformLaw]; positivity, ?_⟩
  simp only [uniformLaw, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')
/-- 证明权重非负且总和为一。 -/ private lemma mulNonnegMatrix {μ : FiniteLaw Ω} {ν : FiniteLaw Ω'} (hμ : μ.IsProbability) (hν : ν.IsProbability) : (μ.productLaw ν).IsProbability := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [FiniteLaw.productLaw, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]
/-- 给出 (uniformLaw s).massOf E 的等价表达式。 -/ private lemma matrixEqFilter (s : Finset Ω) (E : Ω → Prop) : (uniformLaw s).massOf E = #(s.filter E) / #s := by
  simp only [massOf, uniformLaw, sum_const, nsmul_eq_mul, mul_one_div]
/-- 证明条件 E ω。 -/ private lemma suppAux_4 {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.massOf E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold massOf at h
  linarith [hμ.2]
end FiniteLaw
/-- 选取满足条件的整数 m。 -/ private lemma filterBound_18 {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have hMulLeT := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp
/-- 取值为 (filterBound_18 s f).choose。 -/ private def filterBound_21 {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (filterBound_18 s f).choose
/-- 给出 filterBound_21 (s.filter (r.r x ·)) f 的等价表达式。 -/ private lemma filterBoundEq {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : filterBound_21 (s.filter (r.r x ·)) f = filterBound_21 (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩
/-- 证明 2 所需的性质。 -/ private lemma matrixEqL {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (FiniteLaw.uniformLaw s).massOf (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - filterBound_21 (s.filter (r.r x ·)) f)) ≤
      (FiniteLaw.uniformLaw s).massOf fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have hEvalE7 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have hfil : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - filterBound_21 (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - filterBound_21 (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [filterBoundEq s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [filterBoundEq s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (filterBound_21 (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < filterBound_21 (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (filterBound_18 _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - filterBound_21 (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← hfil, ← hEvalE7] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [FiniteLaw.matrixEqFilter, FiniteLaw.matrixEqFilter, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key
/-- 给出 signedOrder q (a * c) 的等价表达式。 -/ private lemma orderEq_2 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : signedOrder q (a * c) = signedOrder q a + signedOrder q c := by
  unfold signedOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring
/-- 证明两组条件等价。 -/ private lemma quotientIff {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))
namespace RefinementState
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : RefinementState K}
/-- 证明 ω.1 ∈ σ.A' 等条件。 -/ private lemma matrixMemProductMem {ω : K × K × K} (h : ω ∈ (σ.tripleLaw B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [RefinementState.tripleLaw, FiniteLaw.uniformLaw, mem_product] using h
/-- 给出 σ.tripleLaw B C 的等价表达式。 -/ private lemma matrixEq_762 : σ.tripleLaw B C = (FiniteLaw.uniformLaw σ.A').productLaw ((FiniteLaw.uniformLaw B).productLaw (FiniteLaw.uniformLaw C)) := by
  simp only [RefinementState.tripleLaw, FiniteLaw.uniformLaw, FiniteLaw.productLaw, card_product, Nat.cast_mul, one_div, mul_inv]
/-- 证明权重非负且总和为一。 -/ private lemma matrixProduct (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.tripleLaw B C).IsProbability :=
  FiniteLaw.matrixAux_213 (hA.product (hB.product hC))
/-- 化简左端为 f τ。 -/ private lemma addEqRange (τ : RefinementState K) (f : RefinementState K → ℝ) (h : τ.A' = σ.A') (hNeA : σ.A'.Nonempty) :
    RefinementState.weightedMean σ τ {σ with A' := ∅} f = f τ := by
  simp only [RefinementState.weightedMean, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast hNeA.card_pos.ne'), one_mul]
/-- 证明所列情形至少成立一种。 -/ private lemma bitEq (hL : EntropyRules) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.TerminalState P A B C ε κ R₀)
    (muAux : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.tripleLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.tripleLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.tripleLaw B C).condEntropy (fun ω => bit ω.1) σ.labeledProduct := by
  obtain ⟨hvAux, -, -, hnc⟩ := hst
  have hIsProbabilityMeasureEqUnfold := matrixProduct hvAux.2.1 hB hC
  have hG := (hL (σ.tripleLaw B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) hIsProbabilityMeasureEqUnfold).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hG0Aux, hle⟩ := hcon
  have hPowLeJ_5 : σ.sumProductEntropy P B C - RefinementState.sumProductEntropy P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.tripleLaw B C).condEntropy (fun ω => bit ω.1) σ.labeledProduct := by
    have h := FiniteLaw.subEq_190 (σ.tripleLaw B C) (fun ω => ω.2.2) σ.labeledProduct
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [RefinementState.labeledProduct, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => muAux (by rw [← h0]; exact (matrixMemProductMem hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotientIff] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [RefinementState.labeledProduct, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [RefinementState.labeledProduct, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotientIff]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) σ.labeledProduct -
      ((σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have hLam8 : σ.remainingEntropy P B C - RefinementState.remainingEntropy P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.tripleLaw B C).condEntropy (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := FiniteLaw.subEq_190 (σ.tripleLaw B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotientIff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotientIff]; exact h)
    rw [← h]
    show (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨hvAux, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvAux.2.1,
      addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvAux.2.1, hPowLeJ_5, hLam8]
    exact hle
  · rw [addEqRange (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl hvAux.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hG0Aux)]
/-- 证明所列情形至少成立一种。 -/ private lemma bitEq_2 (hL : EntropyRules) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.TerminalState P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.tripleLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.tripleLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.tripleLaw B C).condEntropy (fun ω => bit ω.2.2) σ.labeledProduct := by
  obtain ⟨hvAux, -, -, hnc⟩ := hst
  have hIsProbabilityMeasureEqUnfold := matrixProduct hvAux.2.1 hB hC
  have hG := (hL (σ.tripleLaw B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    hIsProbabilityMeasureEqUnfold).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hG0Aux, hle⟩ := hcon
  have hAddSubCancelRightEq : RefinementState.IsAdmissible P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨hvAux.1, hvAux.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨hvAux.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨hvAux.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨hvAux.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have hPowLeJ_5 : σ.sumProductEntropy P B C - RefinementState.sumProductEntropy P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.tripleLaw B C).condEntropy (fun ω => bit ω.2.2) σ.labeledProduct := by
    have h := FiniteLaw.subEq_190 (σ.tripleLaw B C) (fun ω => ω.2.2) σ.labeledProduct
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotientIff] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [RefinementState.labeledProduct, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [RefinementState.labeledProduct, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotientIff]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) σ.labeledProduct -
      ((σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have hLam8 : (σ.tripleLaw B C).condEntropy (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.remainingEntropy P B C - RefinementState.remainingEntropy P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := FiniteLaw.subEq_190 (σ.tripleLaw B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotientIff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotientIff]; exact h)
    have hF := (hL (σ.tripleLaw B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) hIsProbabilityMeasureEqUnfold).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : RefinementState K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨hAddSubCancelRightEq, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [addEqRange (σ := σ) τ _ rfl hvAux.2.1, addEqRange (σ := σ) τ _ rfl hvAux.2.1, hPowLeJ_5]
    exact hle.trans (mul_le_mul_of_nonneg_left hLam8 hε.le)
  · rw [addEqRange (σ := σ) τ _ rfl hvAux.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hG0Aux)]
end RefinementState
end Corollaries.SumProduct
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain
open scoped Classical
/-- 对赋值选取中位数，再应用整数变量的分离估计。 -/ theorem valuationSpread : ValuationSpread := by
  intro ε κ κ₁ K₁ hε hSubMemPow hκ₁ hK₁ hB R₀ K _ _ P A B C σ hBDistinct hCne dirAux_15 muAux hst q hq
  have hL : EntropyRules := suppEqRefin
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (FiniteLaw.uniformLaw σ.A').w a = 1 := (FiniteLaw.matrixAux_213 hA).2
  have hsB : ∑ b ∈ B, (FiniteLaw.uniformLaw B).w b = 1 := (FiniteLaw.matrixAux_213 hBDistinct).2
  have hPowEqMatrix := RefinementState.matrixEq_762 (σ := σ) (B := B) (C := C)
  set μ₂ := (FiniteLaw.uniformLaw B).productLaw (FiniteLaw.uniformLaw C) with hμ₂
  have hMatrixEq_227 : μ₂.IsProbability := FiniteLaw.mulNonnegMatrix (FiniteLaw.matrixAux_213 hBDistinct) (FiniteLaw.matrixAux_213 hCne)
  set filterBoundFilter_4 : K → ℤ := fun a => filterBound_21 (σ.A'.filter (σ.lam.r a ·)) (signedOrder q) with filterBoundFilter
  set filterBoundFilter_3 : K → ℤ := fun c => filterBound_21 (C.filter (σ.mu.r c ·)) (signedOrder q) with filterBoundFilter_2
  have hSEq_3 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (FiniteLaw.uniformLaw σ.A').massOf (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (signedOrder q a - filterBoundFilter_4 a)) ≤
        (FiniteLaw.uniformLaw σ.A').massOf fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => matrixEqL σ.A' σ.lam (signedOrder q) l s hs
  have hSEq_4 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.massOf (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (signedOrder q p.2 - filterBoundFilter_3 p.2)) ≤
        μ₂.massOf fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.massOf (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (signedOrder q p.2 - filterBoundFilter_3 p.2)) =
        (FiniteLaw.uniformLaw C).massOf fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (signedOrder q c - filterBoundFilter_3 c) :=
      FiniteLaw.matrixSumFilterGt _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (signedOrder q c - filterBoundFilter_3 c)
    have e₂ : μ₂.massOf (fun p => Quotient.mk σ.mu p.2 = l) = (FiniteLaw.uniformLaw C).massOf fun c => Quotient.mk σ.mu c = l :=
      FiniteLaw.matrixSumFilterGt _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact matrixEqL C σ.mu (signedOrder q) l s hs
  have hNeA : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => dirAux_15 (by rw [← h0]; exact hst.1.1 hx)
  have hDDistinct : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => muAux (by rw [← h0]; exact hx)
  have hdetAux : ((FiniteLaw.uniformLaw σ.A').productLaw μ₂).Determines σ.labeledProduct
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, signedOrder q ω.1 - filterBoundFilter_4 ω.1 +
          (signedOrder q ω.2.2 - filterBoundFilter_3 ω.2.2))) := by
    rw [← hPowEqMatrix]
    intro ω hω ω' hSc4 h
    obtain ⟨ha, -, hc⟩ := RefinementState.matrixMemProductMem hω
    obtain ⟨ha', -, hc'⟩ := RefinementState.matrixMemProductMem hSc4
    simp only [RefinementState.labeledProduct, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have hordAux : signedOrder q ω.1 + signedOrder q ω.2.2 = signedOrder q ω'.1 + signedOrder q ω'.2.2 := by
      rw [← orderEq_2 q (hNeA _ ha) (hDDistinct _ hc), ← orderEq_2 q (hNeA _ ha') (hDDistinct _ hc'), hz]
    have charZeroSubEqZero : filterBoundFilter_4 ω.1 = filterBoundFilter_4 ω'.1 := filterBoundEq σ.A' σ.lam (signedOrder q) (Quotient.exact hl)
    have hmcImpl : filterBoundFilter_3 ω.2.2 = filterBoundFilter_3 ω'.2.2 := filterBoundEq C σ.mu (signedOrder q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [charZeroSubEqZero, hmcImpl]
    linarith
  have hValuePos_53 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (FiniteLaw.uniformLaw σ.A').condEntropy (fun a => ρ < ((s * (signedOrder q a - filterBoundFilter_4 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (FiniteLaw.uniformLaw σ.A').condEntropy (fun a => ρ < ((s * (signedOrder q a - filterBoundFilter_4 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((FiniteLaw.uniformLaw σ.A').productLaw μ₂).condEntropy (fun ω => ρ < ((s * (signedOrder q ω.1 - filterBoundFilter_4 ω.1) : ℤ) : ℝ)) σ.labeledProduct := by
    intro s ρ _ _
    have h := RefinementState.bitEq hL hst muAux hBDistinct hCne fun a => ρ < ((s * (signedOrder q a - filterBoundFilter_4 a) : ℤ) : ℝ)
    have e₁ : (σ.tripleLaw B C).condEntropy (fun ω => ρ < ((s * (signedOrder q ω.1 - filterBoundFilter_4 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (FiniteLaw.uniformLaw σ.A').condEntropy
          (fun a => ρ < ((s * (signedOrder q a - filterBoundFilter_4 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [hPowEqMatrix]
      exact FiniteLaw.corollariesSumProductGt_2 (FiniteLaw.uniformLaw σ.A') μ₂ hMatrixEq_227.2 (fun a => ρ < ((s * (signedOrder q a - filterBoundFilter_4 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, hPowEqMatrix] at h
    exact h
  have hValuePos_56 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.condEntropy (fun p => ρ < ((s * (signedOrder q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.condEntropy (fun p => ρ < ((s * (signedOrder q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((FiniteLaw.uniformLaw σ.A').productLaw μ₂).condEntropy
            (fun ω => ρ < ((s * (signedOrder q ω.2.2 - filterBoundFilter_3 ω.2.2) : ℤ) : ℝ)) σ.labeledProduct := by
    intro s ρ _ _
    have h := RefinementState.bitEq_2 hL hε hst hBDistinct hCne fun c => ρ < ((s * (signedOrder q c - filterBoundFilter_3 c) : ℤ) : ℝ)
    have e₁ : (σ.tripleLaw B C).condEntropy (fun ω => ρ < ((s * (signedOrder q ω.2.2 - filterBoundFilter_3 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.condEntropy
          (fun p => ρ < ((s * (signedOrder q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [hPowEqMatrix]
      exact FiniteLaw.corollariesSumProductGt (FiniteLaw.uniformLaw σ.A') μ₂ hsA (fun p => ρ < ((s * (signedOrder q p.2 - filterBoundFilter_3 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, hPowEqMatrix] at h
    exact h
  rcases hB (FiniteLaw.uniformLaw σ.A') μ₂ (fun a => signedOrder q a - filterBoundFilter_4 a) (fun a => Quotient.mk σ.lam a)
      (fun p => signedOrder q p.2 - filterBoundFilter_3 p.2) (fun p => Quotient.mk σ.mu p.2) σ.labeledProduct (FiniteLaw.matrixAux_213 hA) hMatrixEq_227
      hSEq_3 hSEq_4 hdetAux hValuePos_53 hValuePos_56 with hzeroA | ⟨Δ, hΔ, hElim3, hexpAux⟩
  · exfalso
    have hpos : ∀ ω ∈ ((FiniteLaw.uniformLaw σ.A').productLaw μ₂).supp, 0 < ((FiniteLaw.uniformLaw σ.A').productLaw μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast hBDistinct.card_pos)) (one_div_pos.2 (by exact_mod_cast hCne.card_pos)))
    have hallAux := FiniteLaw.suppAux_4 (FiniteLaw.mulNonnegMatrix (FiniteLaw.matrixAux_213 hA) hMatrixEq_227) hpos hzeroA
    obtain ⟨b, hb⟩ := hBDistinct
    obtain ⟨c₀, hc₀⟩ := hCne
    obtain ⟨a₀, ha₀⟩ := hA
    have hOneStrictBound_4 : ∀ a ∈ σ.A', signedOrder q a = filterBoundFilter_4 a := fun a ha => by
      have h : signedOrder q a - filterBoundFilter_4 a = 0 :=
        (hallAux (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have hLocGt : ∀ c ∈ C, signedOrder q c = filterBoundFilter_3 c := fun c hc => by
      have h : signedOrder q c - filterBoundFilter_3 c = 0 :=
        (hallAux (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [RefinementState.varyingPlaces, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [hOneStrictBound_4 a ha, hOneStrictBound_4 a' ha']
        exact filterBoundEq σ.A' σ.lam (signedOrder q) hr
    · exact h fun c hc c' hc' hr => by
        rw [hLocGt c hc, hLocGt c' hc']
        exact filterBoundEq C σ.mu (signedOrder q) hr
  · refine ⟨Δ, filterBoundFilter_3, hΔ, fun c _ c' _ h => filterBoundEq C σ.mu (signedOrder q) h, ?_, ?_⟩
    · have e : (σ.tripleLaw B C).meanOf (fun ω => |(signedOrder q ω.2.2 : ℝ) - (filterBoundFilter_3 ω.2.2 : ℝ)|) =
          μ₂.meanOf fun p => |((signedOrder q p.2 - filterBoundFilter_3 p.2 : ℤ) : ℝ)| := by
        rw [hPowEqMatrix]
        refine (FiniteLaw.matrixSumProductRightGt (FiniteLaw.uniformLaw σ.A') μ₂ hsA fun p => |(signedOrder q p.2 : ℝ) - (filterBoundFilter_3 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have hClBallMem : 0 ≤ (FiniteLaw.uniformLaw σ.A').meanOf fun a => |((signedOrder q a - filterBoundFilter_4 a : ℤ) : ℝ)| :=
        FiniteLaw.valueNonneg_294 (FiniteLaw.matrixAux_213 hA) fun _ => abs_nonneg _
      have hRingIntegers : (FiniteLaw.uniformLaw σ.A').meanOf (fun a => |((signedOrder q a - filterBoundFilter_4 a : ℤ) : ℝ)|) +
          μ₂.meanOf (fun p => |((signedOrder q p.2 - filterBoundFilter_3 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := hexpAux
      rw [e]
      linarith
    · rw [hPowEqMatrix]
      refine hElim3.trans (le_of_eq (FiniteLaw.unfoldFilterCongrEq _ fun p hp => ?_))
      have hw : σ.labeledProduct p.1 = σ.labeledProduct p.2 := by simp only [FiniteLaw.fiberPairLaw, mem_filter] at hp; exact hp.2
      have hm : filterBoundFilter_3 p.1.2.2 = filterBoundFilter_3 p.2.2.2 :=
        filterBoundEq C σ.mu (signedOrder q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |signedOrder q p.1.2.2 - filterBoundFilter_3 p.1.2.2 - (signedOrder q p.2.2.2 - filterBoundFilter_3 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M99423 -/
section
noncomputable section
namespace Corollaries.SumProduct.EbFilterTrueTheory
open Finset Real NumberField IsDedekindDomain MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical
variable {Ω α β γ δ : Type}
/-- 估计条件熵的上界。 -/ private lemma suppBound_7 (hE : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.condEntropy (fun ω => (X ω, Z ω)) Y ≤ μ.condEntropy X Y + μ.condEntropy Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith
/-- 证明 μ.condEntropy X W ≤ μ.condEntropy Y W。 -/ private lemma corollariesSumProductLe (hE : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.Determines (fun ω => (W ω, Y ω)) X) : μ.condEntropy X W ≤ μ.condEntropy Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := InjEqLeAntisymmTheory.unfoldMatrixGt μ X Y W
  linarith
/-- 证明 μ.condEntropy X Z ≤ μ.condEntropy X Y。 -/ private lemma suppBound_10 (hE : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.Determines Z Y) : μ.condEntropy X Z ≤ μ.condEntropy X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h
/-- 证明权重非负且总和为一。 -/ private lemma unfoldMatrix_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.fiberPairLaw W).IsProbability := by
  refine ⟨IseqvProductTheory.valueNonneg_72 μ hμ W, ?_⟩
  have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ fun _ => True
  simp only [FiniteLaw.massOf, filter_true] at h
  rw [h]
  exact hμ.2
variable {K : Type} [Field K] [NumberField K]
/-- 以 2 * mvP61 + 2 * icoAux_12 作为左端的上界。 -/ theorem addSubgroupLeMvPoly (hE : EntropyRules) {ε κ mvP61 icoAux_12 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.TerminalState P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.tripleLaw B C).condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) ≤ mvP61)
    (hξ : (σ.tripleLaw B C).condEntropy
      (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ icoAux_12) :
    ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).condEntropy
      (fun x => (exLogCard q m Δ x.1.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        addSubgroupAux_21 q (σ.n q + lift Δ) x.1.2.1, addSubgroupAux_21 q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), localBalls P σ.n x.1.2.1)) ≤ 2 * mvP61 + 2 * icoAux_12 := by
  have hvAux := hst.1
  set μ := σ.tripleLaw B C with fractionalIdeal_5
  have hμ : μ.IsProbability := IseqvProductTheory.isProbabilityMeasureAux hvAux.2.1 hB hC
  set ν := μ.fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1) with hMaxSqrtEq
  have hν : ν.IsProbability := unfoldMatrix_2 μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ localBalls P σ.n x.1.1 = localBalls P σ.n x.2.1 := by
    intro x hx
    simp only [hMaxSqrtEq, fractionalIdeal_5, FiniteLaw.fiberPairLaw, RefinementState.tripleLaw, FiniteLaw.uniformLaw, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := exLogCard q m Δ
  set k : ℤ := σ.n q + lift Δ
  set saValSr : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (saValSr x.1, localBalls P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupAux_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupAux_21 q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => addSubgroupAux_21 q k x.2.2.1
  have hProd8 : ν.condEntropy (fun x => (e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.condEntropy (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    corollariesSumProductLe hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.condEntropy (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.condEntropy X₁ V + ν.condEntropy X₂ V + ν.condEntropy X₃ V + ν.condEntropy X₄ V := by
    have a1 := suppBound_7 hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := suppBound_7 hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := suppBound_7 hE hν X₃ X₄ V
    linarith
  have h₁ : ν.condEntropy X₁ V ≤ icoAux_12 := by
    have s1 := suppBound_10 hE hν X₁ (fun x => saValSr x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.condEntropy X₁ (fun x => saValSr x.1) = μ.condEntropy
        (fun ω => (e ω.2.2, addSubgroupAux_21 q (k + e ω.2.2) (ω.1 * ω.2.2))) saValSr :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E ((e ω.2.2, addSubgroupAux_21 q (k + e ω.2.2) (ω.1 * ω.2.2)), saValSr ω)
    linarith
  have h₂ : ν.condEntropy X₂ V ≤ icoAux_12 := by
    have s0 := corollariesSumProductLe hE hν X₂
      (fun x => (e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have hdetAux : ν.Determines V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, saValSr, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h1Impl, h2', h3Aux, h4Impl⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hvAux.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (hvAux.2.2.2.2 _ h1Impl.1 _ h2'.1 _ h1Impl.2.2 h4Impl))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := suppBound_10 hE hν
      (fun x => (e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V hdetAux
    have s2 : ν.condEntropy (fun x => (e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.condEntropy (fun ω => (e ω.2.2, addSubgroupAux_21 q (k + e ω.2.2) (ω.1 * ω.2.2))) saValSr := by
      refine SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E => ?_
      have hx := SumNbijMemProductTheory.matrixEq_608 σ.A' B C (fun p => (p.1 + p.2, localBalls P σ.n p.1))
        fun x => E ((e x.1.2.2, addSubgroupAux_21 q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), saValSr x.1)
      rw [← SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E ((e ω.2.2, addSubgroupAux_21 q (k + e ω.2.2) (ω.1 * ω.2.2)), saValSr ω)]
      exact hx
    linarith
  have h₃ : ν.condEntropy X₃ V ≤ mvP61 := by
    have s1 := suppBound_10 hE hν X₃ (fun x => localBalls P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.condEntropy X₃ (fun x => localBalls P σ.n x.1.2.1) =
        μ.condEntropy (fun ω => addSubgroupAux_21 q k ω.2.1) (fun ω => localBalls P σ.n ω.2.1) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_3 μ _ hμ fun ω => E (addSubgroupAux_21 q k ω.2.1, localBalls P σ.n ω.2.1)
    linarith
  have h₄ : ν.condEntropy X₄ V ≤ mvP61 := by
    have s1 := suppBound_10 hE hν X₄ (fun x => localBalls P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, localBalls P σ.n x.1.2.1 = localBalls P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have evalIdentity : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [evalIdentity, eb']
      exact MkAddFilterTrueOfMemTheory.subEq_183 P σ.n _ h4
    have s2 : ν.condEntropy X₄ (fun x => localBalls P σ.n x.1.2.1) = ν.condEntropy X₄ (fun x => localBalls P σ.n x.2.2.1) :=
      InjEqLeAntisymmTheory.leAntisymmEq_2 hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have s3A : ν.condEntropy X₄ (fun x => localBalls P σ.n x.2.2.1) =
        μ.condEntropy (fun ω => addSubgroupAux_21 q k ω.2.1) (fun ω => localBalls P σ.n ω.2.1) :=
      SndSwapFstSwapTheory.unfoldMatrixEq ν μ _ _ _ _ fun E =>
        SndSwapFstSwapTheory.unfoldMatrixGt_5 μ _ hμ fun ω => E (addSubgroupAux_21 q k ω.2.1, localBalls P σ.n ω.2.1)
    linarith
  have := hProd8.trans hsplit
  linarith
end Corollaries.SumProduct.EbFilterTrueTheory
end
end

/- P.M81953 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain SubringOrderCond MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
/-- 证明权重非负且总和为一。 -/ private lemma unfoldMatrix_2 {Ω γ : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.fiberPairLaw W).IsProbability := by
  refine ⟨IseqvProductTheory.valueNonneg_72 μ hμ W, ?_⟩
  have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ fun _ => True
  simp only [FiniteLaw.massOf, filter_true] at h
  rw [h]
  exact hμ.2
/-- 给出 addSubgroupAux_21 q k x 的等价表达式。 -/ private lemma addSubgroupAddMemEq (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ addSubgroupAux_16 q k) : addSubgroupAux_21 q k x = addSubgroupAux_21 q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ addSubgroupAux_16 q k
    have := (addSubgroupAux_16 q k).add_mem (show z - x ∈ addSubgroupAux_16 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ addSubgroupAux_16 q k
    have := (addSubgroupAux_16 q k).sub_mem (show z - y ∈ addSubgroupAux_16 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this
/-- 证明 x ∈ addSubgroupAux_21 q k x。 -/ private lemma xMembership_44 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ addSubgroupAux_21 q k x := by
  change x - x ∈ addSubgroupAux_16 q k
  rw [sub_self]
  exact (addSubgroupAux_16 q k).zero_mem
/-- 区分条件成立与否，分段定义 comapEqVal。 -/ private def comapEqVal {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0
/-- 证明 comapEqVal s ∈ s。 -/ private lemma reduceDIteMem {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : comapEqVal s ∈ s := by
  simp only [comapEqVal, h, ↓reduceDIte]
  exact h.some_mem
/-- 用商定义 classesTable_2。 -/ private def classesTable_2 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, addSubgroupAux_21 q (lift Δ + v.1) ((comapEqVal v.2.2.1 - comapEqVal v.2.1) / (comapEqVal v.2.2.2.1 - comapEqVal v.2.2.2.2)))
/-- 给出 classesTable_2 的计算公式。 -/ private lemma classesTableEqLift {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : RefinementState K}
    (muAux : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ addSubgroupAux_16 q (σ.n q + 1)) :
    classesTable_2 q Δ (exLogCard q m Δ x.1.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        addSubgroupAux_21 q (σ.n q + lift Δ) x.1.2.1, addSubgroupAux_21 q (σ.n q + lift Δ) x.2.2.1) =
      (exLogCard q m Δ x.1.2.2, addSubgroupAux_21 q (lift Δ + exLogCard q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [FiniteLaw.fiberPairLaw, RefinementState.tripleLaw, FiniteLaw.uniformLaw, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => muAux (h ▸ hc)
  have hres' : a - a' ∈ addSubgroupAux_16 q (σ.n q) := (addSubgroupIff_5 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (addSubgroupAux_16 q _).zero_mem
  have hn : signedOrder q (a' - a) = σ.n q := by
    rw [valuationEqEq_63]
    rcases hres' with h | h
    · exact absurd (by rw [h]; exact (addSubgroupAux_16 q _).zero_mem) hG
    · by_contra hNeA
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift analyticAtEqEval; omega
  have he := valuationEqBound_2 q m hΔ c
  set e := exLogCard q m Δ c
  set k := σ.n q + lift Δ
  have hY := reduceDIteMem ⟨b, xMembership_44 q k b⟩
  have hY' := reduceDIteMem ⟨b', xMembership_44 q k b'⟩
  have hX := reduceDIteMem ⟨a * c, xMembership_44 q (k + e) (a * c)⟩
  have hX' := reduceDIteMem ⟨a' * c, xMembership_44 q (k + e) (a' * c)⟩
  have ht₀ : (comapEqVal (addSubgroupAux_21 q k b) - comapEqVal (addSubgroupAux_21 q k b')) - (a' - a) ∈ addSubgroupAux_16 q (σ.n q + lift Δ) := by
    have h1 : (comapEqVal (addSubgroupAux_21 q k b) - comapEqVal (addSubgroupAux_21 q k b')) - (a' - a) =
        (comapEqVal (addSubgroupAux_21 q k b) - b) - (comapEqVal (addSubgroupAux_21 q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (addSubgroupAux_16 q k).sub_mem hY hY'
  have minimalPeriodA : (comapEqVal (addSubgroupAux_21 q (k + e) (a' * c)) - comapEqVal (addSubgroupAux_21 q (k + e) (a * c))) - (a' - a) * c ∈
      addSubgroupAux_16 q (σ.n q + lift Δ + e) := by
    have h1 : (comapEqVal (addSubgroupAux_21 q (k + e) (a' * c)) - comapEqVal (addSubgroupAux_21 q (k + e) (a * c))) - (a' - a) * c =
        (comapEqVal (addSubgroupAux_21 q (k + e) (a' * c)) - a' * c) - (comapEqVal (addSubgroupAux_21 q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (addSubgroupAux_16 q (k + e)).sub_mem hX' hX
  have hmem := subMemAddSubgroup_3 q ht hn hlift hc0 he ht₀ minimalPeriodA
  simp only [classesTable_2, Prod.mk.injEq, true_and]
  refine addSubgroupAddMemEq q ?_
  have := (addSubgroupAux_16 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this
/-- 以 σ.closePairMass B C q Δ R₀ 作为左端的上界。 -/ private theorem expBound_216 (hE : EntropyRules) (hC' : MatrixExpCond_4) {ε κ mvP61 icoAux_12 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muAux : (0 : K) ∉ C) (hst : σ.TerminalState P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).massOf
      fun p => p.1.1 - p.2.1 ∉ addSubgroupAux_16 q (σ.n q + 1))
    (hy : (σ.tripleLaw B C).condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) ≤ mvP61)
    (hξ : (σ.tripleLaw B C).condEntropy
      (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ icoAux_12) :
    (κ / 8 * Real.exp (-8 * (2 * mvP61 + 2 * icoAux_12) / κ)) ^ 2 ≤ σ.closePairMass B C q Δ R₀ := by
  have hμ := IseqvProductTheory.isProbabilityMeasureAux hst.1.2.1 hB hC
  have hν := unfoldMatrix_2 (σ.tripleLaw B C) hμ fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)
  have hMap_7 := FilterFilterProductTheory.addSubgroupBound_6 hB hC hst q (σ.n q + 1) h1
  have h5 := EbFilterTrueTheory.addSubgroupLeMvPoly hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ addSubgroupAux_16 q (σ.n q + 1) ∧ R₀ ≤ σ.fiberSize C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 hMap_7
  have hExpEq_64 : κ / 4 / 2 * Real.exp (-2 * (2 * mvP61 + 2 * icoAux_12) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * mvP61 + 2 * icoAux_12) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [hExpEq_64] at hτ
  have h6Aux : κ / 8 * Real.exp (-8 * (2 * mvP61 + 2 * icoAux_12) / κ) ≤ (σ.tripleLaw B C).massOf fun ω =>
      (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (lift Δ + exLogCard q m Δ ω.2.2) ω.2.2) =
        classesTable_2 q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), localBalls P σ.n ω.2.1)) ∧ R₀ ≤ σ.fiberSize C ω.1 ω.2.2 := by
    rw [← SndSwapFstSwapTheory.unfoldMatrixGt_3 (σ.tripleLaw B C) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) hμ]
    refine hτ.trans (IseqvProductTheory.unfoldMatrixLe_3 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨hG2Aux, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (classesTableEqLift muAux hq hΔ m hx hG2Aux).symm
  obtain ⟨b₀, -, hb⟩ := SumProductSumFilterTheory.matrixBound_162 σ.A' B C hB fun a b c =>
    (exLogCard q m Δ c, addSubgroupAux_21 q (lift Δ + exLogCard q m Δ c) c) =
      classesTable_2 q Δ (τ (Quotient.mk σ.F (a, c), localBalls P σ.n b)) ∧ R₀ ≤ σ.fiberSize C a c
  exact IseqvProductTheory.powBoundAux_760 hB hC muAux hst.1 q hΔ m R₀
    (fun f => classesTable_2 q Δ (τ (f, localBalls P σ.n b₀))) (by positivity) (h6Aux.trans hb)
end Corollaries.SumProduct
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset NumberField IsDedekindDomain
open scoped Classical
/-- 证明 0 ≤ IseqvMuTheory.logAux_77 t 等条件。 -/ theorem logNonneg_100 (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ IseqvMuTheory.logAux_77 t ∧ IseqvMuTheory.logAux_77 t ≤ 7 * t := by
  unfold IseqvMuTheory.logAux_77
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith
/-- 以 LeAbsFxyTheory.expLog_6 ε (1 / t) t 作为左端的上界。 -/ theorem expLeExpLog (t : ℕ) (ε : ℝ) (hOneLeMul_9 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ LeAbsFxyTheory.expLog_6 ε (1 / t) t := by
  have ht0Aux : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have subIff_4 : t ≠ 0 := by
      rintro rfl
      norm_num at hOneLeMul_9
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr subIff_4)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨hL0Aux, frameAux_24⟩ := logNonneg_100 t ht
  have hLeq : LeAbsFxyTheory.logAux_77 t = IseqvMuTheory.logAux_77 t := rfl
  have hbc : LeAbsFxyTheory.logAux_115 ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold LeAbsFxyTheory.logAux_115
    rw [hLeq]
    have h1 : 2 * IseqvMuTheory.logAux_77 t / ε ≤ 2 * IseqvMuTheory.logAux_77 t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : IseqvMuTheory.logAux_77 t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right frameAux_24 ht0Aux
    nlinarith
  unfold LeAbsFxyTheory.expLog_6
  have e : -4 * LeAbsFxyTheory.logAux_115 ε t / (1 / (t : ℝ)) = -(4 * t * LeAbsFxyTheory.logAux_115 ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith
/-- 估计 1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) 的上界。 -/ theorem powLeExp_38 (t : ℕ) (ε κ : ℝ) (hOneLeMul_9 : 1 ≤ ε * t) (hOneLeMul_8 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε (1 / t) t)) + 2 *
          (IseqvMuTheory.logAux_77 t +
        (IseqvMuTheory.logAux_77 t + 2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have ht0Aux : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have subIff_4 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLeMul_9
  have hOneLeIffNeZeroEq_12 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr subIff_4
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hOneLeIffNeZeroEq_12
  have hDivLeIffEq_2 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have hDivLeIffEq_5 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := expLeExpLog t ε hOneLeMul_9
  have hExpEqExpNeg : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [hExpEqExpNeg] at hs
  set sF := LeAbsFxyTheory.expLog_6 ε (1 / t) t with hsF
  set L := IseqvMuTheory.logAux_77 t with hL
  obtain ⟨hL0Aux, frameAux_24⟩ := logNonneg_100 t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have hsF0 : 0 < sF := lt_of_lt_of_le hs0 hs
  have hl2Aux := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  set mvP61 := 2 * Real.log 2 / (ε * sF) with hMvPolyNonneg_2
  have hMvPolyEqMulNonneg : 0 ≤ mvP61 := div_nonneg (by linarith) (by positivity)
  have hMvPolyEqBy_20 : mvP61 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have honeA : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [hMvPolyNonneg_2, div_le_iff₀ (by positivity)]
    nlinarith
  have hMvPolyEqBy_12 : (L + mvP61) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + mvP61) / ε = (L + mvP61) * (1 / ε) := by ring
      _ ≤ (L + mvP61) * t := mul_le_mul_of_nonneg_left    hDivLeIffEq_2 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) ht0Aux
  have hMvPolyEqDivNonneg : 0 ≤ (L + mvP61) / ε := div_nonneg (by linarith) hε.le
  have ht2Aux : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have addBd7 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have idealMembershipAddBound : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have hA3 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) hE1
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right addBd7 (by linarith)
  set X := 2 * mvP61 + 2 * (L + (L + mvP61) / ε) with hX
  have hClBallMem : 0 ≤ X := by rw [hX]; linarith
  have hXLeMax : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have hE2Aux : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have hnatImpl : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ hOneLeIffNeZeroEq_12
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hRealEqTrue : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast hnatImpl
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left hXLeMax (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := idealMembershipAddBound.trans (le_mul_of_one_le_right (by positivity) hE1)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left hE2Aux (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left hDivLeIffEq_5 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have e3A : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3A]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2
/-- 从同一乘积纤维中的分离得到大纤维中局部邻近的概率下界。 -/ theorem valuationConcentration : ValuationConcentration := by
  intro t ε κ hOneLeMul_9 hOneLeMul_8 hA R₀ K _ _ P A B C σ hB hC muAux hst q hq Δ m hscAux
  have hE : EntropyRules := suppEqRefin
  have hC' : MatrixExpCond_4 := sizesCond suppEqRefin
  have ht0Aux : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have subIff_4 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLeMul_9
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero subIff_4
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set mvP61 := 2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε (1 / t) t) with hMvPolyNonneg_2
  set icoAux_12 := IseqvMuTheory.logAux_77 t + (IseqvMuTheory.logAux_77 t + mvP61) / ε with hMvPolyEqBy_12
  have hqPImpl : q ∈ P := (mem_filter.1 hq).1
  have h1 := MatrixCondNumFieldCond.SumProductRightMkAddTheory.addStrictBound_6 hA hB hC hst hqPImpl
  obtain ⟨x₀, hx₀⟩ := LeAbsFxyTheory.expLogLeFilter hE hC' hε hκ₁ hK₁ hB hC muAux hst hqPImpl hscAux
  have hpos : 0 < LeAbsFxyTheory.expLog_6 ε (1 / t) t := by
    unfold LeAbsFxyTheory.expLog_6; positivity
  have hy := ProductSubsetProductCardSdiffAddTheory.liftLeLog_2 hE hε hpos hB hC hst hqPImpl hscAux.1 x₀ hx₀
  have hξ := IseqvMuTheory.liftLeLog hE hε hK₁ hB hC muAux hst hqPImpl hscAux hy
  exact (powLeExp_38 t ε κ hOneLeMul_9 hOneLeMul_8).trans (expBound_216 hE hC' hκ hB hC muAux hst hqPImpl hscAux.1 m h1 hy hξ)
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M37201 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module AbcStatement
open scoped Pointwise Classical
/-- 利用指数与对数的对应关系把正阶数条件转回乘法不等式。 -/ private theorem oneLtY {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy
/-- 对元素和逆元分别取支撑集，得到赋值非零的素位只有有限多个。 -/ private theorem heightOneSpectrumDistinct_8 {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | signedOrder q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, signedOrder] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact oneLtY (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply oneLtY
    rw [map_inv₀, WithZero.log_inv]
    omega
/-- 降低邻近比例下界或放宽偏差上界时，原来的集合族仍然适用。 -/ private theorem mulLeMulOfNonnegRightCastNonneg_2 {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : WeightedCluster K κ K₁ R₀) : WeightedCluster K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, hNeA, hwt, hsum, hclAux, hbig, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, hNeA, hwt, hsum, hclAux, hbig, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩
/-- 把乘法因子 b 用二的 b 次幂控制。 -/ private theorem powBd166 {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)
/-- 把熵精度取为目标精度的七十分之一，构造有限素位集并逐位选取偏差尺度，得到带权集合族。 -/ theorem extractCluster : ClusterExtraction := by
  intro cardBound_312 cardBd oneLeLam_3 cardBound_313 cardBound_314 n u R₀ hu hR₀ K _ _ hdegAux A B C N hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hAlgEqEval⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hAlgEqEval] at hu
  have hX : X = 300000000 * m := by rw [hAlgEqEval, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have hs2Aux : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have hZImpl : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hZImpl
  have hF1Aux : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((powBd166 (by omega)).trans hY)
  have hMap_2 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (powBd166 (by omega)).trans hY
  have frameCond_2 : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [hs2Aux]; omega)).trans hY
  have hmapSpan : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [hs2Aux]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hs2Aux]; omega))
  have hPowEqPowLePowRight_211 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hs2Aux]; omega)
  -- 把两条小像集假设中的指数损失写成 η，熵估计使用 η 的七十分之一。
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hValueNonneg_21 : 0 < η := by positivity
  have hOneBd22 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hSMemR : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [hSMemR]; positivity
  have normAddLe : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have hSubMemPow : η / 70 ≤ 1 := by linarith
  have hPowStrictBound_2 : 1 ≤ η / 70 * s := le_of_eq (by rw [hSMemR, hη]; field_simp)
  have hSupportMembership_2 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [hSMemR, hη]; field_simp
    linarith
  have hValueNonneg_22 : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have hCardBd13 : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have ht0Aux : (0 : ℝ) < t := by rw [normAddLe]; positivity
  have hOneLeMul_9 : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [hSMemR, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have hOneLeMul_8 : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hPowEqPowLePowRight_211
  have carrierAux_33 : EntropyContraction (η / 70) (1 / 2 ^ (50 * s)) := cardBound_312 s (η / 70) hSubMemPow hPowStrictBound_2
  have hCardBoundEq_4 : ConditionalSpread (η / 70) (1 / (t : ℝ)) t := by rw [normAddLe]; exact cardBd s (η / 70) hSubMemPow hPowStrictBound_2
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have hNa : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have hMulEqEqSqrt : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have hLogLeAdd_3 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast hNa)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hLogBound_43 : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast hMulEqEqSqrt)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hLog3 := Real.log_two_gt_d9
  have hPowEq_839 : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have hExpBd9 : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) hPowEq_839
    linarith
  have hLogEqFilter : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast hdegAux
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogEqBy : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have hPowEqBy_260 : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast hF1Aux
    rw [hm] at this; push_cast at this; exact this
  have coeffAux_54 : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLogEqBy hLogEqLogNonneg_19 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [hSMemR]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := hExpBd9
  have hstart := oneLeLam_3 s η hOneBd22 hSupportMembership_2 K A B C N hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl coeffAux_54 hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hMulEqMulLeMulOfNonnegLeft_4 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have hPowEq_514 : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast hMap_2
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  -- 将 A 与 C 中元素的非零赋值位合在一起，并添入一个素位以确保非空。
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (heightOneSpectrumDistinct_8 x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have absoluteValueAux_13 : ∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  -- 先细分至不能继续，再为各相关素位选取尺度和整数中心。
  obtain ⟨σ, hHstartHdisjLogBound, hσ⟩ := hstartHdisj suppEqRefin logBound_194 countA η (1 / 2 ^ (50 * s)) R₀ K P A B C N (dyadicClasses K)
    hValueNonneg_21 hOneBd22 hValueNonneg_22 hCardBd13 hR₀ hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl hP absoluteValueAux_13 hR hMulEqMulLeMulOfNonnegLeft_4 hstart hAB hAC
  have htrAux := productCardPos (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ hValueNonneg_22 hCardBd13 hR₀
    hB hC hA0Aux hC0Aux absoluteValueAux_13 hHstartHdisjLogBound hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := cardBound_313 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 hSubMemPow (by positivity) ht0Aux hCardBoundEq_4 R₀ K P
        A B C σ hB hC hA0Aux hC0Aux hσ q hq
      exact ⟨Δ, m', hΔ, cardBound_314 t (η / 70) (1 / 2 ^ (50 * s)) hOneLeMul_9 hOneLeMul_8 carrierAux_33 R₀ K P A B C σ hB hC hC0Aux hσ q hq Δ m' hΔ⟩
  refine mulLeMulOfNonnegRightCastNonneg_2 ?_ (by exact_mod_cast frameCond_2) htrAux
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmapSpan)
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M90448 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Height
/-- 数域嵌入诱导有理线性单射，故定义域次数不超过目标域次数。 -/ private lemma finrankBound_125 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective
/-- 嵌入保持整系数多项式关系，因而保持例外性。 -/ private lemma exceptionalGtAlgebraMap {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : Exceptional e t) : Exceptional e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm
/-- 由高度的三角不等式，减一使绝对对数高度至多增加 log 2。 -/ private lemma affineHeightBound_20 {K : Type} [Field K] [NumberField K] (x : K) : affineHeight (x - 1) ≤ affineHeight x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold affineHeight
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith
/-- 在各坐标生成的子域应用高度界，再利用绝对高度不变性与素位比较返回原域。 -/ theorem normalizeDiscriminant : NormalizeDiscriminant := by
  intro metricStrictBound G elimBd4 r k g ε hKLeG hrgImpl hSingleEqBy K _ _ hK S s u T hT hs hu hS hsTImpl logNumField_3 hexc
  -- 只保留由 s 和 u 各坐标生成的子域，以便用这些坐标的高度控制判别式。
  obtain ⟨K', _, _, φ, v, hvAux, hgen⟩ := intermediateFieldAdjoin_18 K (k + 1) (Fin.cons s u)
  have hv0Aux : φ (v 0) = s := by simpa using hvAux 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using hvAux j.succ
  obtain ⟨affineHeightFinsupp, Q, hAddLeS, hzeroA, hunit⟩ := szBd K K' φ S
  have coeffAux_54 : finrank ℚ K' ≤ finrank ℚ K := finrankBound_125 φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← hv0Aux, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have hHdiscEq : ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply hexc
    convert exceptionalGtAlgebraMap φ _ _ h using 2 with o
    cases o <;> simp [hv0Aux, hvs]
  have hQ : ∀ p ∉ Q, signedOrder p (v 0) = 0 ∧ ∀ j : Fin k, signedOrder p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [hv0Aux]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := elimBd4 g k hKLeG K' (coeffAux_54.trans (hK.trans hrgImpl))
    (v 0) (fun j => v j.succ) hs' hu' hHdiscEq Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with finrankAux_36
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [finrankAux_36]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * affineHeight x := fun x => by
    unfold affineHeight; rw [← finrankAux_36]; field_simp
  have logHeightAux_13 : ∀ j : Fin k, affineHeight (v j.succ) = affineHeight (u j) := fun j => by rw [← affineHeightFinsupp, hvs]
  have hX : 0 ≤ ∑ j, affineHeight (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * affineHeight (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← logHeightAux_13]
          have := affineHeightBound_20 (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := hSingleEqBy
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have diffExp : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hLogHeightSucc : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← affineHeightFinsupp, hv0Aux]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk diffExp) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  -- 利用生成性估计判别式，再比较原域与子域中按次数归一化的有限位贡献。
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine metricStrictBound r K' (k + 1) v T (coeffAux_54.trans hK) hT hgen fun j => ?_
    rw [← affineHeightFinsupp, hvAux j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hsTImpl
    · simpa using logNumField_3 i
  have helimAux_2 : (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (signedOrder p (v j.succ - 1)) : ℝ) * logNorm p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := hzeroA (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, logNorm p ≤ (∑ q ∈ S, logNorm q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at hAddLeS
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine helimAux_2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hk2Aux : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, hLogHeightSucc, hdisc, hk2Aux, hQ', hG]
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

end
