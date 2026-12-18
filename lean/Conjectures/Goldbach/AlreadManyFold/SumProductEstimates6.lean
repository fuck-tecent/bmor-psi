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

/- P.M36504 -/
section
noncomputable section
namespace Corollaries.SumProduct.UniformConcaveOnNegMulLogTheory
open Finset Real
open scoped Classical
/-- 估计 ∑ i ∈ s, negMulLog (q i) 的上界。 -/ theorem negBd {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have hAevalGtElim : 0 ≤ Q := Finset.sum_nonneg hq
  rcases hAevalGtElim.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have hNeA : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hNeA.card_pos
  have hJA : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have hInrMembership : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [hInrMembership] at hJA
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJA
  have diffExp : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at hJA
    exact le_of_mul_le_mul_left hJA (by positivity)
  have hexpAux : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl hexpAux, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith
/-- 估计 negMulLog (g + h) 的上界。 -/ theorem negMulLogBound_2 {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith
namespace FiniteLaw
variable {Ω α β : Type}
/-- 给出 μ.massOf P 的等价表达式。 -/ theorem addEq_1121 (μ : Corollaries.SumProduct.FiniteLaw Ω) (P E : Ω → Prop) :
    μ.massOf P = μ.massOf (fun ω => P ω ∧ E ω) + μ.massOf (fun ω => P ω ∧ ¬ E ω) := by
  simp only [Corollaries.SumProduct.FiniteLaw.massOf]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]
/-- 化简左端为 μ.massOf E。 -/ theorem suppEq_27 (μ : Corollaries.SumProduct.FiniteLaw Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.massOf (fun ω => E ω ∧ Y ω = y) = μ.massOf E := by
  simp only [Corollaries.SumProduct.FiniteLaw.massOf]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
/-- 化简左端为 1。 -/ theorem oneEq_384 (μ : Corollaries.SumProduct.FiniteLaw Ω) (hμ : μ.IsProbability) : μ.massOf (fun _ => True) = 1 := by
  simp only [Corollaries.SumProduct.FiniteLaw.massOf]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2
/-- 化简左端为 μ.entropyOf X。 -/ theorem unfoldMatrixGt_2 {γ : Type} (μ : Corollaries.SumProduct.FiniteLaw Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.entropyOf (fun ω => e (X ω)) = μ.entropyOf X := by
  simp only [Corollaries.SumProduct.FiniteLaw.entropyOf]
  have himgAux : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [himgAux, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]
/-- 估计有限和的上界。 -/ theorem suppLeNegMulLog (μ : Corollaries.SumProduct.FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.massOf fun ω => E ω ∧ Y ω = y) + μ.massOf (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have hzeroA : ∀ v ∈ F, v ∉ s → (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v hFAux_2 hvs
    simp only [Corollaries.SumProduct.FiniteLaw.massOf]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, hvAux, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨hFAux_2, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 hFAux_2).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← hvAux]
    · rw [← hvAux]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hFAux_2 hvs => by rw [hzeroA v hFAux_2 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hFAux_2 hvs => hzeroA v hFAux_2 hvs).symm
  have h3 : ∑ v ∈ F, (μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω) = μ.massOf fun ω => E ω ∧ Y ω = y := by
    simp only [Corollaries.SumProduct.FiniteLaw.massOf]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v hvAux => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 hvAux).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v hvAux => ?_) ?_) hk
    · exact (Finset.mem_filter.1 hvAux).2
    · intro v hvAux v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub hvAux)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.massOf fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact negBd s _ k hnn hcard
end FiniteLaw
variable {Ω α β : Type}
/-- 估计 μ.condEntropy X Y 的上界。 -/ theorem logBound_322 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (hgood : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (hallAux : #(μ.supp.image X) ≤ n) :
    μ.condEntropy X Y ≤ Real.log 2 + Real.log M + μ.massOf (fun ω => ¬ G ω) * Real.log n := by
  have hUnivGtGood : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) hallAux
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.massOf P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.massOf fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.massOf fun ω => ¬ G ω ∧ Y ω = y with hh
  have hSLeUniv : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.massOf fun ω => (X ω, Y ω) = v) - negMulLog (μ.massOf fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.massOf fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.massOf fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.massOf fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [FiniteLaw.addEq_1121 μ _ G]
      exact negMulLogBound_2 (hnn _) (hnn _)
    have hY : μ.massOf (fun ω => Y ω = y) = g y + h y := by
      rw [FiniteLaw.addEq_1121 μ _ G]
      simp only [hg, hh, Corollaries.SumProduct.FiniteLaw.massOf]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := negBd (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := FiniteLaw.suppLeNegMulLog μ hμ X Y G y M (hgood y)
    have hB := FiniteLaw.suppLeNegMulLog μ hμ X Y (fun ω => ¬ G ω) y n (by convert hUnivGtGood y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.massOf fun ω => (X ω, Y ω) = v)) (by
      intro v hvAux
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hvAux
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum hSLeUniv
  rw [Finset.sum_sub_distrib] at key
  simp only [Corollaries.SumProduct.FiniteLaw.condEntropy, Corollaries.SumProduct.FiniteLaw.entropyOf]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.massOf G := FiniteLaw.suppEq_27 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.massOf fun ω => ¬ G ω := FiniteLaw.suppEq_27 μ _ Y
  have coeff52 := FiniteLaw.addEq_1121 μ (fun _ => True) G
  simp only [true_and] at coeff52
  rw [FiniteLaw.oneEq_384 μ hμ] at coeff52
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hLog3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have hDetEqBy : μ.massOf G ≤ 1 := by linarith
  nlinarith
/-- 给出 n * negMulLog (p / n) 的等价表达式。 -/ theorem negMulLogEq_4 {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'
section Uniform
variable {γ δ ζ : Type}
/-- 在本节中使用经典逻辑判定命题。 -/ local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
/-- 给出 (FiniteLaw.uniformLaw s).massOf E 的等价表达式。 -/ theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (FiniteLaw.uniformLaw s).massOf E = #(s.filter E) / #s := by
  simp only [Corollaries.SumProduct.FiniteLaw.massOf, Corollaries.SumProduct.FiniteLaw.uniformLaw, Finset.sum_const, nsmul_eq_mul]
  ring
/-- 证明权重非负且总和为一。 -/ theorem matrixAux_213 (s : Finset Ω) (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [Corollaries.SumProduct.FiniteLaw.uniformLaw, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'
/-- 化简左端为 card ((A ×ˢ C).filter P) * card B。 -/ theorem filterEq_48 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl
/-- 化简左端为 card ((A ×ˢ C).filter P)。 -/ theorem filterEq_44 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl
/-- 证明含熵的等式。 -/ theorem matrixEq_1075 (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).entropyOf (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).entropyOf (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have hSneImpl : S.Nonempty := hA.product (hB.product hC)
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have himgAux : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, hvAux, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, hvAux⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, hvAux⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, hvAux, rfl⟩
  have hIsProbabilityMeasureEqUnfold : ∀ v, ∀ b ∈ B, (FiniteLaw.uniformLaw S).massOf (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (FiniteLaw.uniformLaw S).massOf (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [matrixEqFilter, matrixEqFilter]
    have e1 := filterEq_44 A B C (fun p => F p = v) hb
    have e2 := filterEq_48 A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    erw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self hToRealEqENNReal_2.ne', mul_one]
  simp only [Corollaries.SumProduct.FiniteLaw.entropyOf]
  have hsupp : (FiniteLaw.uniformLaw S).supp = S := rfl
  erw [hsupp, himgAux, Finset.sum_product]
  have htermA : ∀ v, ∑ b ∈ B, negMulLog ((FiniteLaw.uniformLaw S).massOf fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((FiniteLaw.uniformLaw S).massOf fun ω => F (ω.1, ω.2.2) = v) +
        (FiniteLaw.uniformLaw S).massOf (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [hIsProbabilityMeasureEqUnfold v b hb], Finset.sum_const, nsmul_eq_mul,
      negMulLogEq_4 hToRealEqENNReal_2]
  rw [Finset.sum_congr rfl fun v _ => htermA v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := FiniteLaw.suppEq_27 (FiniteLaw.uniformLaw S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, FiniteLaw.oneEq_384 _ (matrixAux_213 S hSneImpl), one_mul]
end Uniform
/-- 证明含条件熵的等式。 -/ theorem matrixEq_557 {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [Corollaries.SumProduct.FiniteLaw.condEntropy]
  have hrel := FiniteLaw.unfoldMatrixGt_2 (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).entropyOf (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).entropyOf (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, matrixEq_1075 A B C hA hB hC (fun p => (X p, Y p)),
    matrixEq_1075 A B C hA hB hC Y]
  ring
end Corollaries.SumProduct.UniformConcaveOnNegMulLogTheory
end
end

/- P.M34798 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical
/-- 给出 (FiniteLaw.uniformLaw s).entropyOf V 的等价表达式。 -/ private lemma matrixEqLog_6 {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (FiniteLaw.uniformLaw s).entropyOf V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold FiniteLaw.entropyOf
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have hIsProbabilityMeasureEqUnfold : (FiniteLaw.uniformLaw s).massOf (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [FiniteLaw.massOf, FiniteLaw.uniformLaw, div_eq_mul_inv]
  rw [hIsProbabilityMeasureEqUnfold, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring
/-- 用ω'定义 corollariesSumProduct_4。 -/ private def corollariesSumProduct_4 {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}
/-- 证明含条件熵的等式。 -/ private lemma matrixEqLog_8 {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (FiniteLaw.uniformLaw s).condEntropy X Y = (∑ ω ∈ s, (Real.log (corollariesSumProduct_4 s Y ω) -
      Real.log (corollariesSumProduct_4 s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [FiniteLaw.condEntropy, matrixEqLog_6, matrixEqLog_6, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [corollariesSumProduct_4]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]
/-- 证明权重非负且总和为一。 -/ private lemma matrixAux_213 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [FiniteLaw.uniformLaw]; positivity, ?_⟩
  simp only [FiniteLaw.uniformLaw, Finset.sum_const, nsmul_eq_mul]
  field_simp
/-- 以 card t * M 作为基数的上界。 -/ private lemma mulBoundAux_361 {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (corollariesSumProduct_4 s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (corollariesSumProduct_4 s f ω : ℝ) ≤ M} with hSdef
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM
/-- 给出 σ.sumProductEntropy P B C 的等价表达式。 -/ private lemma logEq_70 {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : RefinementState K) (hC : (0 : K) ∉ C) :
    σ.sumProductEntropy P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) ω) +
        Real.log (corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [RefinementState.sumProductEntropy, RefinementState.tripleLaw, matrixEqLog_8, matrixEqLog_8, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, localBalls P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold corollariesSumProduct_4
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold corollariesSumProduct_4
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring
/-- 化简左端为 card B * σ.fiberSize C ω.1 ω.2.2。 -/ private lemma quotientEqSubmatrix {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : RefinementState K)
    (ω : K × K × K) :
    corollariesSumProduct_4 (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      (#B) * σ.fiberSize C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold corollariesSumProduct_4 RefinementState.fiberSize
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
/-- 证明 1 ≤ corollariesSumProduct_4 s Y ω。 -/ private lemma oneBound_276 {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ corollariesSumProduct_4 s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩
/-- 估计 corollariesSumProduct_4 s Y ω 的上界。 -/ private lemma cardLeCardMemFilterLe {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : corollariesSumProduct_4 s Y ω ≤ corollariesSumProduct_4 t Z ω :=
  Finset.card_le_card fun ω' hSc4 => by
    rw [Finset.mem_filter] at hSc4 ⊢
    exact ⟨hst hSc4.1, h ω' hSc4.1 hSc4.2⟩
/-- 给出 corollariesSumProduct_4 s Y ω 的等价表达式。 -/ private lemma cardFilterCongrEq {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : corollariesSumProduct_4 s Y ω = corollariesSumProduct_4 s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)
/-- 证明条件 Count。 -/ theorem countA : Count := by
  unfold Count
  intro hE η κ R₀ K _ _ P A B C N n₀ setoidAux_21 L hη hOneBd22 hκ hCardBd13 hR₀ hA hB hC hA0Aux hC0Aux hAN hBN hCNImpl hR hm hmuImpl hsum hprodA
    hres hL hdisj hcover hPowLeJ_5
  have hProductEq : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have hValuePos_45 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast hProductEq.card_pos
  have hMulAssocEq_2 : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have hToRealEqENNReal : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hCPos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have hNpos : (0 : ℝ) < N := by linarith
  set m := Real.log N with hMEqAdd
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hMulEqDivLeIff : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have hMulLeOne_4 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with hTdef
  have hT : 0 < T := by positivity
  have hLogBound_37 : Real.log T = η * m - Real.log 10 := by
    rw [hTdef, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have hSetoid_2 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hLogEq_360 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) hSetoid_2.ne'
  have hLogLePow_15 : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with hAddEq_8
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [hAddEq_8]; linarith
  have hValueNonneg : 0 < δ := by linarith
  have hTBound_4 : δ ≤ Real.log T := by rw [hLogBound_37, hAddEq_8, hLogEq_360]; linarith
  have hPowEqLam : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨hSetoid_10, hSetoid_11⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_12, hSetoid_9⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_13, hSetoid_8⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = corollariesSumProduct_4 (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk setoidAux_21 ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨hSetoid_5, hSetoid_7⟩ : ∃ f : RefinementState K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = corollariesSumProduct_4 (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, localBalls P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hSetoid_4, hSetoid_6⟩ : ∃ f : RefinementState K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = corollariesSumProduct_4 (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have nonnegativeLeMax : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' hNeA
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' hNeA))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have hMatrixNonneg_4 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ hSetoid_5 τ ω ∧ hSetoid_5 τ ω ≤ hSetoid_10 ω := by
    intro τ hτ ω hω
    rw [hSetoid_7, hSetoid_11]
    exact ⟨oneBound_276 _ hω, cardLeCardMemFilterLe (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hByEq_561 : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ hSetoid_4 τ ω ∧ hSetoid_4 τ ω ≤ hSetoid_12 ω := by
    intro τ hτ ω hω
    rw [hSetoid_6, hSetoid_9]
    exact ⟨oneBound_276 _ hω, cardLeCardMemFilterLe (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have hmiss_2 : ∀ τ ∈ L, τ.SizesCond P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, hSetoid_5 τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [hSetoid_7]
    unfold corollariesSumProduct_4
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have haaAux : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst haaAux
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, hSetoid_4 τ ω = #B * τ.fiberSize C ω.1 ω.2.2 := fun τ _ ω => by
    rw [hSetoid_6, quotientEqSubmatrix]
  have hstart : (RefinementState.range5 A n₀ setoidAux_21).sumProductEntropy P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_10 ω) +
      Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [logEq_70 P B C _ hC0Aux]
    simp only [RefinementState.range5]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hSetoid_11, hSetoid_8, cardFilterCongrEq (fun ω => (ω.1 + ω.2.1, localBalls P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      cardFilterCongrEq (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk setoidAux_21 ω.2.2))
        (fun ω => (Quotient.mk setoidAux_21 ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' hSc4
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' hSc4).1 ω.1 (hmem ω hω).1, and_true]
  have hLogEqSum : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.sumProductEntropy P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (hSetoid_5 τ ω) + Real.log (hSetoid_4 τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [logEq_70 P B C τ hC0Aux]
    simp only [← hSetoid_7, ← hSetoid_6]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [matrixEqLog_8] at hmuImpl
  simp only [← hSetoid_9, ← hSetoid_8] at hmuImpl
  have hLam8 : (RefinementState.range5 A n₀ setoidAux_21).remainingEntropy P B C ≤ 6 * m := by
    have hP := matrixAux_213 hProductEq
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (hProductEq.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have hMulBound_56 : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have hSetoid : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have hFieldEq_5 : (#C : ℝ) ≤ N := by exact_mod_cast hCNImpl
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have hLogEqLogMul : Real.log (N * N) = 2 * m := by rw [Real.log_mul hNpos.ne' hNpos.ne']; ring
    unfold RefinementState.remainingEntropy RefinementState.tripleLaw
    simp only [RefinementState.range5]
    have t1 := hb (fun ω => ω.1) (fun ω => localBalls P n₀ ω.1) A N (fun ω h => (hmem ω h).1) hMulBound_56
    have t2 := hb (fun ω => ω.2.1) (fun ω => localBalls P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) hSetoid
    have t3A := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) hMulBound_56
    have univPiFinset := hb (fun ω => ω.2.2) (fun ω => Quotient.mk setoidAux_21 ω.2.2) C N (fun ω h => (hmem ω h).2.2) hFieldEq_5
    have ltOfLeOfNeSubAddCancel := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd setoidAux_21) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [hLogEqLogMul] at ltOfLeOfNeSubAddCancel
    linarith
  have hPowEq_384 : (#{ω ∈ A ×ˢ B ×ˢ C | (hSetoid_10 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hSetoid_11]
    refine (mulBoundAux_361 _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [hMulAssocEq_2]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hPowEqLam, hTdef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hMulEqBy_120 : (#{ω ∈ A ×ˢ B ×ˢ C | (hSetoid_12 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [hSetoid_9]
    refine (mulBoundAux_361 _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [hMulAssocEq_2]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right hprodA (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [hPowEqLam, hTdef]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hLogEq_261 : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω) ∧
      0 ≤ Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (hLogEq_261 (hMatrixNonneg_4 τ hτ ω hω).1 (hMatrixNonneg_4 τ hτ ω hω).2),
      sub_nonneg.mpr (hLogEq_261 (hByEq_561 τ hτ ω hω).1 (hByEq_561 τ hτ ω hω).2)⟩
  have coreAux_95 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
          (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
          (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by positivity
      by_cases h1 : (hSetoid_10 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have hl1Aux : Real.log (#C * T) < Real.log (hSetoid_10 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul hCPos.ne' hT.ne'] at hl1Aux
        have hl2Aux : Real.log (hSetoid_5 τ ω) ≤ Real.log #C := hLogEq_261 (hMatrixNonneg_4 τ hτ ω hω).1 (hmiss_2 τ hτ hd ω hω)
        have hEvalEq_3 : δ ≤ (Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.fiberSize C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := fun ω hω => by
        obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.fiberSize C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.fiberSize C ω.1 ω.2.2 < R₀,
              2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) := by
            refine Finset.sum_le_sum fun ω hSc4 => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp hSc4
            obtain ⟨he1, he2Impl⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by positivity
            by_cases h2 : (hSetoid_12 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have hl1Aux : Real.log (#B * T) < Real.log (hSetoid_12 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul hToRealEqENNReal_2.ne' hT.ne'] at hl1Aux
              have hlt' : (hSetoid_4 τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hToRealEqENNReal_2
              have hl2Aux : Real.log (hSetoid_4 τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (hByEq_561 τ hτ ω hω).1) hlt'
              rw [Real.log_mul hToRealEqENNReal_2.ne' hSetoid_2.ne'] at hl2Aux
              have hEvalEq_3 : δ ≤ (Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)) := by
                rw [hAddEq_8, hLogEq_360]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
                  (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have hFactorialEqBy : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
        (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hPowEq_384
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact hMulEqBy_120
    rw [nonnegativeLeMax] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, nonnegativeLeMax]
          simp
      _ ≤ _ := Finset.sum_le_sum coreAux_95
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (hSetoid_10 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (hSetoid_12 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
            (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have hSeq : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
        (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_10 ω) + Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (hSetoid_5 τ ω) + Real.log (hSetoid_4 τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (hSetoid_12 ω) - Real.log (hSetoid_13 ω)) := by
    rw [nonnegativeLeMax (fun ω => Real.log (hSetoid_10 ω) + Real.log (hSetoid_13 ω) - Real.log #C - Real.log #B),
      nonnegativeLeMax (fun ω => Real.log (hSetoid_12 ω) - Real.log (hSetoid_13 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, hLogEqSum] at hPowLeJ_5
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (hSetoid_10 ω) - Real.log (hSetoid_5 τ ω)) +
    (Real.log (hSetoid_12 ω) - Real.log (hSetoid_4 τ ω))) with hSdef
  have hRangeEqEq_5 : η / 70 * (RefinementState.range5 A n₀ setoidAux_21).remainingEntropy P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left hLam8 (by positivity)
  have hLogEqBy_343 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [hSeq, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ hValuePos_45] at hLogEqBy_343
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have h1Impl : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left h1Impl hValuePos_45
    rwa [le_div_iff₀ hValueNonneg] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have h6Aux : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have h8Aux : κ * η * m = η * m * κ := by ring
  have hLog3 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith
end Corollaries.SumProduct
end
end

/- P.M14702 -/
section
noncomputable section
namespace Corollaries.SumProduct.MatrixCondNumFieldCond.SumProductRightMkAddTheory
open Finset Real NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
section Laws
variable {Ω Ω₁ Ω₂ α β : Type}
/-- 给出 μ.entropyOf X 的等价表达式。 -/ private lemma suppEq_28 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.massOf fun ω' => X ω' = X ω) := by
  unfold FiniteLaw.entropyOf
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.massOf fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.massOf fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, FiniteLaw.massOf]
  ring
/-- 证明 μ.entropyOf X = μ.entropyOf Y。 -/ private lemma suppEqSumCongrEq (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.entropyOf X = μ.entropyOf Y := by
  rw [suppEq_28, suppEq_28]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.massOf fun ω' => X ω' = X ω) = μ.massOf fun ω' => Y ω' = Y ω := by
    unfold FiniteLaw.massOf
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]
/-- 化简左端为 μ₁.massOf E。 -/ private lemma mulEqAndTrueGt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.1) = μ₁.massOf E := by
  unfold FiniteLaw.massOf FiniteLaw.productLaw
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]
/-- 化简左端为 μ₂.massOf E。 -/ private lemma mulEqTrueAndGt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (E : Ω₂ → Prop) :
    (μ₁.productLaw μ₂).massOf (fun ω => E ω.2) = μ₂.massOf E := by
  unfold FiniteLaw.massOf FiniteLaw.productLaw
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]
/-- 证明权重非负且总和为一。 -/ private lemma matrixAux_584 {s : Finset Ω} (hs : s.Nonempty) : (FiniteLaw.uniformLaw s).IsProbability := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [FiniteLaw.uniformLaw], ?_⟩
  simp only [FiniteLaw.uniformLaw, sum_const, nsmul_eq_mul]
  field_simp
end Laws
/-- 证明两组条件等价。 -/ private lemma huHcardIffSub {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    localBalls P n x = localBalls P n y ↔ ∀ q ∈ P, x - y ∈ SubringOrderCond.addSubgroupAux_16 q (n q) := by
  constructor
  · intro h q hq
    exact (SubringOrderCond.addSubgroupIff_5 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (SubringOrderCond.addSubgroupIff_5 q n x y hq).2 (h q hq)
    · simp [localBalls, hq]
/-- 证明两组条件等价。 -/ private lemma updateIffAdd {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    localBalls P (Function.update n q (n q + 1)) x = localBalls P (Function.update n q (n q + 1)) y ↔
      localBalls P n x = localBalls P n y ∧ x - y ∈ SubringOrderCond.addSubgroupAux_16 q (n q + 1) := by
  simp only [huHcardIffSub]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases hqqAux : q' = q
    · rw [hqqAux] at h1 ⊢
      simp only [Function.update_self] at h1
      exact SubringOrderCond.addSubgroupBound q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne hqqAux] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases hqqAux : q' = q
    · rw [hqqAux]
      simpa using h'
    · simpa [Function.update_of_ne hqqAux] using h q' hq'
omit [NumberField K] in
/-- 证明两组条件等价。 -/ private lemma subIff_56 (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]
/-- 证明两侧 condEntropy 的值相同。 -/ private lemma updateEqAdd_4 {Ω : Type} (μ : FiniteLaw Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.condEntropy Z (fun ω => (S ω, localBalls P n (Z ω))) -
        μ.condEntropy Z (fun ω => (S ω, localBalls P (Function.update n q (n q + 1)) (Z ω))) =
      μ.condEntropy (fun ω => (Z ω : K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1))) (fun ω => (S ω, localBalls P n (Z ω))) := by
  have e1 : μ.entropyOf (fun ω => (Z ω, (S ω, localBalls P n (Z ω)))) =
      μ.entropyOf (fun ω => (Z ω, (S ω, localBalls P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine suppEqSumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.entropyOf (fun ω => (S ω, localBalls P (Function.update n q (n q + 1)) (Z ω))) =
      μ.entropyOf (fun ω => ((Z ω : K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1)), (S ω, localBalls P n (Z ω)))) := by
    refine suppEqSumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, updateIffAdd n hq, subIff_56]
    tauto
  unfold FiniteLaw.condEntropy
  rw [e1, e2]
  ring
/-- 证明两侧 condEntropy 的值相同。 -/ private lemma updateEqAdd_3 {Ω : Type} (μ : FiniteLaw Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.condEntropy Z (fun ω => localBalls P n (Z ω)) -
        μ.condEntropy Z (fun ω => localBalls P (Function.update n q (n q + 1)) (Z ω)) =
      μ.condEntropy (fun ω => (Z ω : K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1))) (fun ω => localBalls P n (Z ω)) := by
  have e1 : μ.entropyOf (fun ω => (Z ω, localBalls P n (Z ω))) =
      μ.entropyOf (fun ω => (Z ω, localBalls P (Function.update n q (n q + 1)) (Z ω))) := by
    refine suppEqSumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.entropyOf (fun ω => localBalls P (Function.update n q (n q + 1)) (Z ω)) =
      μ.entropyOf (fun ω => ((Z ω : K ⧸ SubringOrderCond.addSubgroupAux_16 q (n q + 1)), localBalls P n (Z ω))) := by
    refine suppEqSumCongrEq μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, updateIffAdd n hq, subIff_56]
    tauto
  unfold FiniteLaw.condEntropy
  rw [e1, e2]
  ring
/-- 给出 σ.tripleLaw B C 的等价表达式。 -/ private lemma matrixEq_762 (σ : RefinementState K) (B C : Finset K) :
    σ.tripleLaw B C = (FiniteLaw.uniformLaw σ.A').productLaw (FiniteLaw.uniformLaw (B ×ˢ C)) := by
  simp only [RefinementState.tripleLaw, FiniteLaw.uniformLaw, FiniteLaw.productLaw]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp
/-- 反证得 κ 所需的性质。 -/ theorem addStrictBound_6 {ε κ : ℝ} (hA : EntropyContraction ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.TerminalState P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.tripleLaw B C).fiberPairLaw fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)).massOf
      fun p => p.1.1 - p.2.1 ∉ SubringOrderCond.addSubgroupAux_16 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have hNeA : σ.A'.Nonempty := hV.2.1
  set S := SubringOrderCond.addSubgroupAux_16 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (FiniteLaw.uniformLaw σ.A').IsProbability := matrixAux_584 hNeA
  have hP₂ : (FiniteLaw.uniformLaw (B ×ˢ C)).IsProbability := matrixAux_584 (hB.product hC)
  have hPowEqMatrix := matrixEq_762 σ B C
  have hdetAux : ((FiniteLaw.uniformLaw σ.A').productLaw (FiniteLaw.uniformLaw (B ×ˢ C))).Determines
      (fun ω : K × K × K => (ω.1 + ω.2.1, localBalls P σ.n ω.1))
      (fun ω => (localBalls P σ.n ω.1, localBalls P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [huHcardIffSub] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have hElim3 : (((FiniteLaw.uniformLaw σ.A').productLaw (FiniteLaw.uniformLaw (B ×ˢ C))).fiberPairLaw
      (fun ω : K × K × K => (ω.1 + ω.2.1, localBalls P σ.n ω.1))).massOf
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have htRank : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, subIff_56]
    rw [htRank, ← hPowEqMatrix]
    exact hle
  have locAux_63 := hA (FiniteLaw.uniformLaw σ.A') (FiniteLaw.uniformLaw (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => localBalls P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => localBalls P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) hP₁ hP₂ hdetAux hElim3
  have t1 : (FiniteLaw.uniformLaw σ.A').condEntropy (fun a => (a : K ⧸ S)) (fun a => localBalls P σ.n a) =
      (σ.tripleLaw B C).condEntropy (fun ω => (ω.1 : K ⧸ S)) (fun ω => localBalls P σ.n ω.1) := by
    rw [hPowEqMatrix]
    exact (SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _
      fun E => mulEqAndTrueGt _ _ hP₂ fun a : K => E ((a : K ⧸ S), localBalls P σ.n a)).symm
  have t2 : (FiniteLaw.uniformLaw (B ×ˢ C)).condEntropy (fun p : K × K => (p.1 : K ⧸ S)) (fun p => localBalls P σ.n p.1) =
      (σ.tripleLaw B C).condEntropy (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => localBalls P σ.n ω.2.1) := by
    rw [hPowEqMatrix]
    exact (SndSwapFstSwapTheory.unfoldMatrixEq _ _ _ _ _ _
      fun E => mulEqTrueAndGt _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), localBalls P σ.n p.1)).symm
  rw [t1, t2, ← hPowEqMatrix] at locAux_63
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((updateIffAdd σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hNeA.card_pos.ne'
    have spanUniv_33 : ∀ f : RefinementState K → ℝ, RefinementState.weightedMean σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [RefinementState.weightedMean, hc]
    rw [spanUniv_33, spanUniv_33]
    have e1 := updateEqAdd_4 (σ.tripleLaw B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := updateEqAdd_3 (σ.tripleLaw B C) σ.n hq (fun ω : K × K × K => ω.1)
    have e3A := updateEqAdd_3 (σ.tripleLaw B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : RefinementState.tripleLaw B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.tripleLaw B C := rfl
    rw [← hn', ← hS] at e1 e2 e3A
    have e2' := congrArg (fun t => ε * t) e2
    have e3' := congrArg (fun t => ε * t) e3A
    simp only [RefinementState.sumProductEntropy, RefinementState.remainingEntropy, hl]
    linarith
end Corollaries.SumProduct.MatrixCondNumFieldCond.SumProductRightMkAddTheory
end
end

/- P.M72173 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical
namespace FiniteLaw
variable {Ω α β : Type}
/-- 给出 μ.massOf E 的等价表达式。 -/ private theorem suppEq_10 (μ : FiniteLaw Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.massOf E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  unfold massOf
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl
/-- 给出 μ.entropyOf X 的等价表达式。 -/ private theorem suppEq_30 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = -∑ ω ∈ μ.supp, μ.w ω * Real.log (μ.massOf fun ω' => X ω' = X ω) := by
  unfold entropyOf
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_image' _ fun i _ => ?_
  have h : ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.massOf fun ω' => X ω' = X j)) =
      ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.massOf fun ω' => X ω' = X i)) :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [h, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
  simp only [massOf]
  ring
/-- 给出 μ.condEntropy T V 的等价表达式。 -/ private theorem suppEq_3 (μ : FiniteLaw Ω) (T : Ω → α) (V : Ω → β) :
    μ.condEntropy T V = ∑ ω ∈ μ.supp, μ.w ω * (Real.log (μ.massOf fun ω' => V ω' = V ω) -
      Real.log (μ.massOf fun ω' => (T ω', V ω') = (T ω, V ω))) := by
  rw [condEntropy, suppEq_30, suppEq_30]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
/-- 证明 μ.w ω ≤ μ.massOf E。 -/ private theorem singleLeSumMemFilterLe_2 (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hE : E ω) : μ.w ω ≤ μ.massOf E :=
  Finset.single_le_sum (f := μ.w) (fun x _ => hw x) (Finset.mem_filter.2 ⟨hω, hE⟩)
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private theorem unfoldMatrixLe (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.massOf E ≤ μ.massOf F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hω).1,
      h ω (Finset.mem_filter.1 hω).1 (Finset.mem_filter.1 hω).2⟩) fun ω _ _ => hw ω
/-- 证明 μ.massOf E 非负。 -/ private theorem valueNonneg_44 (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hw ω
end FiniteLaw
open FiniteLaw in
/-- 证明条件 SizesCond_2。 -/ theorem sizesCond : SizesCond_2 := by
  intro hframesAux Ω α β μ T V E K γ hμ hγ hK hE
  have hw := hμ.1
  have hK0 : 0 ≤ K := (hframesAux μ T V V hμ).1.trans hK
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ, ∀ ω, q ω = μ.massOf fun ω' => V ω' = V ω := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, ∀ ω, p ω = μ.massOf fun ω' => (T ω', V ω') = (T ω, V ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-2 * K / γ) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hwp : ∀ ω ∈ μ.supp, μ.w ω ≤ p ω := fun ω hω => (hp ω) ▸ singleLeSumMemFilterLe_2 μ hw hω rfl
  have hpq : ∀ ω, p ω ≤ q ω := fun ω => by
    rw [hp, hq]
    exact unfoldMatrixLe μ hw fun ω' _ h => (Prod.mk.inj h).2
  have hq0Aux : ∀ ω, 0 ≤ q ω := fun ω => (hq ω) ▸ valueNonneg_44 μ hw _
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => (hp ω) ▸ valueNonneg_44 μ hw _
  have hsum : ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) ≤ K := by
    simpa only [hq, hp, suppEq_3] using hK
  have htermA : ∀ ω ∈ μ.supp, 0 ≤ μ.w ω * (Real.log (q ω) - Real.log (p ω)) := fun ω hω => by
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · have hp' : 0 < p ω := h.trans_le (hwp ω hω)
      exact mul_nonneg h.le (sub_nonneg.2 (Real.log_le_log hp' (hpq ω)))
  have hUnivGtGood : μ.massOf (fun ω => ¬ c * q ω ≤ p ω) ≤ γ / 2 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨ω₁, hω₁, hG₁, hpos₁⟩ : ∃ ω ∈ μ.supp, ¬ c * q ω ≤ p ω ∧ 0 < μ.w ω := by
      by_contra hno
      have : μ.massOf (fun ω => ¬ c * q ω ≤ p ω) ≤ 0 := by
        rw [suppEq_10]
        refine Finset.sum_nonpos fun ω hω => ?_
        split_ifs with hG
        · exact le_rfl
        · exact not_lt.1 fun hpos => hno ⟨ω, hω, hG, hpos⟩
      linarith
    have hstrict : ∀ ω ∈ μ.supp, ¬ c * q ω ≤ p ω → 0 < μ.w ω →
        2 * K / γ < Real.log (q ω) - Real.log (p ω) := fun ω hω hG hpos => by
      have hp' : 0 < p ω := hpos.trans_le (hwp ω hω)
      have hq' : 0 < q ω := hp'.trans_le (hpq ω)
      have := Real.log_lt_log hp' (not_le.1 hG)
      rw [Real.log_mul hc0.ne' hq'.ne', hc, Real.log_exp] at this
      have e : -2 * K / γ = -(2 * K / γ) := by ring
      linarith
    have hlt2 : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) <
        ∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0 := by
      refine Finset.sum_lt_sum (fun ω hω => ?_) ⟨ω₁, hω₁, ?_⟩
      · by_cases hG : c * q ω ≤ p ω
        · simp [hG]
        · rw [ite_eq_left hG, ite_eq_left hG]
          rcases (hw ω).eq_or_lt with h | h
          · simp [← h]
          · exact (mul_lt_mul_of_pos_left (hstrict ω hω hG h) h).le
      · rw [ite_eq_left hG₁, ite_eq_left hG₁]
        exact mul_lt_mul_of_pos_left (hstrict ω₁ hω₁ hG₁ hpos₁) hpos₁
    have hsub : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0) ≤
        ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      split_ifs <;> first | exact le_rfl | exact htermA ω hω
    have hleft : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) =
        μ.massOf (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      rw [suppEq_10, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    have hKle : K ≤ μ.massOf (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      have h2 : 0 ≤ 2 * K / γ := div_nonneg (by linarith) hγ.le
      have h3 : γ / 2 * (2 * K / γ) = K := by field_simp
      have h4 := mul_le_mul_of_nonneg_right hlt.le h2
      linarith
    linarith
  have arithmeticEffectiveForm_61 : γ / 2 ≤ μ.massOf (fun ω => E ω ∧ c * q ω ≤ p ω) := by
    have : μ.massOf E ≤ μ.massOf (fun ω => E ω ∧ c * q ω ≤ p ω) + μ.massOf (fun ω => ¬ c * q ω ≤ p ω) := by
      simp only [suppEq_10, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := hw ω
      by_cases hEImpl : E ω <;> by_cases hG : c * q ω ≤ p ω <;> simp [hEImpl, hG, this]
    linarith
  have hNeA : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ.massOf E = 0 := by simp [massOf, h]
    linarith
  have hmax : ∀ v : β, ∃ x ∈ μ.supp, ∀ x' ∈ μ.supp,
      μ.massOf (fun ω => E ω ∧ T ω = T x' ∧ V ω = v) ≤ μ.massOf (fun ω => E ω ∧ T ω = T x ∧ V ω = v) :=
    fun v => Finset.exists_max_image _ _ hNeA
  choose x₀ _ hx₀ using hmax
  refine ⟨fun v => T (x₀ v), ?_⟩
  show γ / 2 * Real.exp (-2 * K / γ) ≤ μ.massOf fun ω => E ω ∧ T ω = T (x₀ (V ω))
  have ha : c * μ.massOf (fun ω => E ω ∧ c * q ω ≤ p ω) ≤
      ∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0 := by
    rw [suppEq_10, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    by_cases hEImpl : E ω
    · by_cases hG : c * q ω ≤ p ω
      · rw [ite_eq_left ⟨hEImpl, hG⟩, ite_eq_left hEImpl]
        rcases (hw ω).eq_or_lt with h | h
        · simp [← h]
        · have hq' : 0 < q ω := h.trans_le ((hwp ω hω).trans (hpq ω))
          rw [div_mul_eq_mul_div, le_div_iff₀ hq']
          nlinarith [mul_le_mul_of_nonneg_left hG (hw ω)]
      · rw [ite_eq_right fun e => hG e.2, ite_eq_left hEImpl, mul_zero]
        exact mul_nonneg (div_nonneg (hw ω) (hq0Aux ω)) (hp0 ω)
    · rw [ite_eq_right fun e => hEImpl e.1, ite_eq_right hEImpl, mul_zero]
  have hb : (∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0) =
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.massOf (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') := by
    have lhs : ∀ ω, (if E ω then μ.w ω / q ω * p ω else 0) =
        ∑ ω' ∈ μ.supp, if E ω ∧ T ω' = T ω ∧ V ω' = V ω then μ.w ω / q ω * μ.w ω' else 0 := by
      intro ω
      rw [hp ω, suppEq_10, Finset.mul_sum]
      by_cases hEImpl : E ω
      · rw [ite_eq_left hEImpl]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h : T ω' = T ω ∧ V ω' = V ω
        · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left ⟨hEImpl, h⟩]
        · rw [ite_eq_right fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩, ite_eq_right fun e => h e.2, mul_zero]
      · rw [ite_eq_right hEImpl]
        exact (Finset.sum_eq_zero fun ω' _ => ite_eq_right fun e => hEImpl e.1).symm
    have rhs : ∀ ω', μ.w ω' / q ω' * μ.massOf (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') =
        ∑ ω ∈ μ.supp, if E ω ∧ T ω = T ω' ∧ V ω = V ω' then μ.w ω' / q ω' * μ.w ω else 0 := by
      intro ω'
      rw [suppEq_10, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun ω _ => lhs ω, Finset.sum_congr rfl fun ω' _ => rhs ω', Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω ∧ T ω' = T ω ∧ V ω' = V ω
    · have hqqAux : q ω' = q ω := by rw [hq ω', hq ω, h.2.2]
      rw [ite_eq_left h, ite_eq_left   ⟨h.1, h.2.1.symm, h.2.2.symm⟩, hqqAux]
      ring
    · rw [ite_eq_right h, ite_eq_right fun e => h ⟨e.1, e.2.1.symm, e.2.2.symm⟩]
  have hSuppBound : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.massOf (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') ≤
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.massOf (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') :=
    Finset.sum_le_sum fun ω' hSc4 =>
      mul_le_mul_of_nonneg_left (hx₀ (V ω') ω' hSc4) (div_nonneg (hw ω') (hq0Aux ω'))
  have hd : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.massOf (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') ≤
      μ.massOf (fun ω => E ω ∧ T ω = T (x₀ (V ω))) := by
    simp only [suppEq_10, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : E ω ∧ T ω = T (x₀ (V ω))
    · rw [ite_eq_left h]
      have hBddDegreeEq_12 : ∀ ω' ∈ μ.supp,
          μ.w ω' / q ω' * (if E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω' then μ.w ω else 0) =
            μ.w ω / q ω * (if V ω' = V ω then μ.w ω' else 0) := by
        intro ω' _
        by_cases hvAux : V ω = V ω'
        · have hqqAux : q ω' = q ω := by rw [hq ω', hq ω, hvAux]
          rw [ite_eq_left ⟨h.1, by rw [←   hvAux]; exact h.2, hvAux⟩, ite_eq_left hvAux.symm, hqqAux]
          ring
        · rw [ite_eq_right fun e => hvAux e.2.2, ite_eq_right fun e => hvAux e.symm, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hBddDegreeEq_12, ← Finset.mul_sum, ← suppEq_10, ← hq ω]
      rcases (hq0Aux ω).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact hw ω
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun ω' _ => ?_).le
      rw [ite_eq_right, mul_zero]
      rintro ⟨hEImpl, hT, hvAux⟩
      exact h ⟨hEImpl, by rw [hvAux]; exact hT⟩
  calc γ / 2 * Real.exp (-2 * K / γ) = c * (γ / 2) := by rw [hc]; ring
    _ ≤ c * μ.massOf (fun ω => E ω ∧ c * q ω ≤ p ω) := mul_le_mul_of_nonneg_left arithmeticEffectiveForm_61 hc0.le
    _ ≤ _ := ha
    _ = _ := hb
    _ ≤ _ := hSuppBound
    _ ≤ _ := hd
end Corollaries.SumProduct
end
end

/- P.M39317 -/
section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical
variable {K : Type} [Field K] [NumberField K]
namespace RefinementState
variable (σ : RefinementState K) (C : Finset K)
/-- 用积定义 idlInc。 -/ private noncomputable def idlInc (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2
/-- 取值为 (σ.idlInc C y).image Prod.snd。 -/ private noncomputable def valBd9 (y : K × K) : Finset K := (σ.idlInc C y).image Prod.snd
/-- 证明两组条件等价。 -/ private lemma idealInclusionIffLam {y p : K × K} :
    p ∈ σ.idlInc C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter
/-- 证明 y ∈ σ.idlInc C y。 -/ private lemma yMemIdealInclusion_2 {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.idlInc C y :=
  (σ.idealInclusionIffLam C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩
/-- 证明 σ.idlInc C p = σ.idlInc C y。 -/ private lemma univ7 {y p : K × K} (hp : p ∈ σ.idlInc C y) : σ.idlInc C p = σ.idlInc C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.idealInclusionIffLam C).1 hp
  ext z
  rw [σ.idealInclusionIffLam C, σ.idealInclusionIffLam C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩
/-- 证明 y ∈ σ.idlInc C p。 -/ private lemma yMemIdealInclusion {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.idlInc C y) : y ∈ σ.idlInc C p := by
  rw [σ.univ7 C hp]; exact σ.yMemIdealInclusion_2 C hy
/-- 证明 σ.idlInc C y ⊆ σ.A' ×ˢ C。 -/ private lemma idealInclusionInclusion (y : K × K) : σ.idlInc C y ⊆ σ.A' ×ˢ C := filter_subset _ _
/-- 证明条件 InjOn。 -/ private lemma injOnIdealInclusion (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.idlInc C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨hPowLeJ_6, h1, -⟩ := (σ.idealInclusionIffLam C).1 hp
  obtain ⟨-, h1Impl, -⟩ := (σ.idealInclusionIffLam C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hPowLeJ_6).2)
  have : p.1 = p'.1 := by
    rw [← e] at h1Impl
    exact mul_right_cancel₀ hc (h1.trans h1Impl.symm)
  exact Prod.ext this e
/-- 证明 card (σ.valBd9 C y) = card (σ.idlInc C y)。 -/ private lemma valuationBoundEqIdealInclusion (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.valBd9 C y) = #(σ.idlInc C y) :=
  card_image_of_injOn (σ.injOnIdealInclusion C h0 y)
/-- 给出 ∑ c ∈ σ.valBd9 C y, g c 的等价表达式。 -/ private lemma valuationBoundEqIdealInclusion_2 (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.valBd9 C y, g c = ∑ p ∈ σ.idlInc C y, g p.2 :=
  sum_image (σ.injOnIdealInclusion C h0 y)
/-- 证明 σ.valBd9 C p = σ.valBd9 C y。 -/ private lemma valuationBoundEq_49 {y p : K × K} (hp : p ∈ σ.idlInc C y) : σ.valBd9 C p = σ.valBd9 C y := by
  rw [valBd9, valBd9, σ.univ7 C hp]
/-- 证明 c ∈ C ∧ σ.mu.r y.2 c。 -/ private lemma cMembership_10 {y : K × K} {c : K} (hc : c ∈ σ.valBd9 C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨hPowLeJ_6, -, -, h⟩ := (σ.idealInclusionIffLam C).1 hp
  exact ⟨(mem_product.1 hPowLeJ_6).2, h⟩
/-- 化简左端为 ∑ y ∈ σ.A' ×ˢ C, h y。 -/ private lemma idealInclusionEqSum (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.idlInc C y, h p) / #(σ.idlInc C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.idlInc C y, h p) / #(σ.idlInc C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.idlInc C y then h p / #(σ.idlInc C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.idealInclusionInclusion C y)]
        exact sum_congr rfl fun p hp => by rw [σ.univ7 C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.idlInc C p then h p / #(σ.idlInc C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.idlInc C y
        · simp only [hpy, σ.yMemIdealInclusion C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.idlInc C p := fun h => hpy (σ.yMemIdealInclusion C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.idealInclusionInclusion C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.idlInc C p) := by exact_mod_cast card_pos.2 ⟨p, σ.yMemIdealInclusion_2 C hp⟩
        field_simp
/-- 给出有限和的等价表达式。 -/ private lemma valuationBoundEq_48 (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.valBd9 C y, G (σ.valBd9 C y) c) / #(σ.valBd9 C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.valBd9 C y) y.2 := by
  rw [← σ.idealInclusionEqSum C (fun p => G (σ.valBd9 C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.valuationBoundEqIdealInclusion_2 C h0, σ.valuationBoundEqIdealInclusion C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.valuationBoundEq_49 C hp]
/-- 将左端的有限和写成右端的基数。 -/ private lemma rangeEq_35 (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]
/-- 证明两组条件等价。 -/ private lemma idealInclusionIff_4 {B : Finset K} {ω dim29 : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.labeledProduct ω = σ.labeledProduct dim29 ↔ (ω.1, ω.2.2) ∈ σ.idlInc C (dim29.1, dim29.2.2) := by
  rw [σ.idealInclusionIffLam C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [RefinementState.labeledProduct, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
/-- 证明含基数的等式。 -/ private lemma sumEq_795 {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.tripleLaw B C).meanOf (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.rangeEq_35 C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]
/-- 证明含基数的等式。 -/ private lemma suppEq_7 {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.tripleLaw B C).fiberPairLaw σ.labeledProduct).massOf (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.valBd9 C y).filter (E y.1 y.2)) : ℝ) / #(σ.valBd9 C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ dim29 ∈ X, (σ.tripleLaw B C).massOf (fun ω => σ.labeledProduct ω = σ.labeledProduct dim29) =
      (#B) * #(σ.idlInc C (dim29.1, dim29.2.2)) / #X := by
    intro dim29 _
    rw [FiniteLaw.massOf, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.idlInc C (dim29.1, dim29.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.idlInc C (dim29.1, dim29.2.2) <;> simp [h, σ.idealInclusionIff_4 C hω, RefinementState.tripleLaw, FiniteLaw.uniformLaw, hX]
    rw [σ.rangeEq_35 C B (fun a c => if (a, c) ∈ σ.idlInc C (dim29.1, dim29.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.idealInclusionInclusion C _), sum_const, nsmul_eq_mul]
    ring
  rw [FiniteLaw.massOf, sum_filter]
  have hsupp : ((σ.tripleLaw B C).fiberPairLaw σ.labeledProduct).supp = (X ×ˢ X).filter (fun p => σ.labeledProduct p.1 = σ.labeledProduct p.2) := by
    ext p; simp [FiniteLaw.fiberPairLaw, RefinementState.tripleLaw, FiniteLaw.uniformLaw, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.valBd9 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.valBd9 C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.idlInc C (ω.1, ω.2.2)) / #X) with hvAux
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.idlInc C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.yMemIdealInclusion_2 C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.idlInc C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' hSc4 => ?_) ?_
    · have hw : ((σ.tripleLaw B C).fiberPairLaw σ.labeledProduct).w (ω, ω') = v := by
        show (σ.tripleLaw B C).w ω * (σ.tripleLaw B C).w ω' / (σ.tripleLaw B C).massOf (fun x => σ.labeledProduct x = σ.labeledProduct ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.labeledProduct ω = σ.labeledProduct ω' ↔ (ω'.1, ω'.2.2) ∈ σ.idlInc C (ω.1, ω.2.2) := eq_comm.trans (σ.idealInclusionIff_4 C hSc4)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.idlInc C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.rangeEq_35 C B (fun a c => if (a, c) ∈ σ.idlInc C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.idlInc C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.idlInc C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.idealInclusionInclusion C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.valBd9 C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.idlInc C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [RefinementState.valBd9, filter_image]
      exact card_image_of_injOn ((σ.injOnIdealInclusion C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.valuationBoundEqIdealInclusion C h0, hvAux, hXY]
    field_simp
  rw [σ.rangeEq_35 C B (fun a c => (#((σ.valBd9 C (a, c)).filter (E a c)) : ℝ) / #(σ.valBd9 C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp
/-- 估计 (card (σ.A' ×ˢ C) : ℝ) 的上界。 -/ private lemma filterBound_20 {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (hUnivGtGood : (#(σ.thinFactors B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idlInc C y)) := by
  have hToRealEqENNReal_2 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.idlInc C (a, c)) < R₀) : ℝ) ≤
      (#C) / 2 + (if a ∈ σ.thinFactors B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.thinFactors B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.idlInc C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀) =
          (#B) * #(C.filter fun c => σ.fiberSize C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.fiberSize C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.idlInc C (a, c)) < R₀) = #(C.filter fun c => σ.fiberSize C a c < R₀) := rfl
      rw [e]
      nlinarith
  have cardAux_126 : #((σ.A' ×ˢ C).filter fun y => #(σ.idlInc C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.idlInc C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.idlInc C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.thinFactors B C R₀) * #C / 2 := by
    rw [cardAux_126, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.thinFactors B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have coeff52 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.idlInc C y))
  simp_rw [not_le] at coeff52
  have hCardEq_17 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idlInc C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.idlInc C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast coeff52
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith
end RefinementState
/-- 区分条件成立与否，分段定义 comapEqVal。 -/ private noncomputable def comapEqVal (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0
omit [NumberField K] in
/-- 证明 comapEqVal Γ ∈ Γ。 -/ private lemma reduceDIteMem {Γ : Finset K} (h : Γ.Nonempty) : comapEqVal Γ ∈ Γ := by
  simp only [comapEqVal, h, ↓reduceDIte]
  exact h.choose_spec
omit [Field K] [NumberField K] in
/-- 将左端的基数写成右端的有限和。 -/ private lemma filterEq_12 (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl
omit [NumberField K] in
/-- 证明 w c < 2 * w c'。 -/ private lemma mulStrictBound_21 {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (dyadicClasses K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith
/-- 证明条件 ClusterOfTerminal。 -/ theorem productCardPos : ClusterOfTerminal := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ hCardBd13 hR₀ hB hC dirAux_15 muAux hP hmuImpl hst hscAux
  obtain ⟨hvalAux, -, hUnivGtGood, -⟩ := hst
  choose! Δ m hscAux using hscAux
  have hYne : (σ.A' ×ˢ C).Nonempty := hvalAux.2.1.product hC
  have hPowEqPowPos : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast hYne.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.valBd9 C),
      (#((σ.A' ×ˢ C).filter fun y => σ.valBd9 C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.valBd9 C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.valBd9 C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have hNeA : ∀ y ∈ σ.A' ×ˢ C, (σ.valBd9 C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.yMemIdealInclusion_2 C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.valBd9 C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.valBd9 C y = Γ) / #(σ.A' ×ˢ C),
    σ.varyingPlaces P C, Δ, fun q Γ => m q (comapEqVal Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨hNeA y hy, fun h => muAux (σ.cMembership_10 C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨hcCImpl, h1⟩ := σ.cMembership_10 C hc
    obtain ⟨hAddEq_126, h2⟩ := σ.cMembership_10 C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, mulStrictBound_21 (ne_of_mem_of_not_mem hcCImpl muAux) (ne_of_mem_of_not_mem hAddEq_126 muAux)
      (hmuImpl hr)⟩
    by_cases hqPImpl : q ∈ P
    · simp only [RefinementState.varyingPlaces, mem_filter, not_and, not_or, not_not] at hq
      exact (hq hqPImpl).2 c hcCImpl c' hAddEq_126 hr
    · rw [hP q hqPImpl c (mem_union_right _ hcCImpl), hP q hqPImpl c' (mem_union_right _ hAddEq_126)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ hPowEqPowPos]
    have h4 := σ.filterBound_20 C hB hCardBd13 hUnivGtGood
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.valBd9 C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.idlInc C y) :=
      filter_congr fun y _ => by rw [σ.valuationBoundEqIdealInclusion C muAux]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, hexpAux, -⟩, hmatchImpl⟩ := hscAux q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q (comapEqVal Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.valuationBoundEq_48 C muAux fun Γ c => |(signedOrder q c : ℝ) - m q (comapEqVal Γ)|]
      rw [σ.sumEq_795 C hB fun _ c => |(signedOrder q c : ℝ) - m q c|] at hexpAux
      refine le_trans (le_of_eq ?_) hexpAux
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hPowLeJ_6, h1⟩ := σ.cMembership_10 C (reduceDIteMem (hNeA y hy))
      rw [← hm _ (mem_product.1 hy).2 _ hPowLeJ_6 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine hmatchImpl.trans (le_of_eq ?_)
      rw [RefinementState.closePairMass, σ.suppEq_7 C hB muAux fun a c c' =>
        R₀ ≤ σ.fiberSize C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.valBd9 C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.valuationBoundEq_48 C muAux G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.fiberSize C y.1 y.2 = #(σ.valBd9 C y) := (σ.valuationBoundEqIdealInclusion C muAux y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := filterEq_12 (σ.valBd9 C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp
end Corollaries.SumProduct
end

end
