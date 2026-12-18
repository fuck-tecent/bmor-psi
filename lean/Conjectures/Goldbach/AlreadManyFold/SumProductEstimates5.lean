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

/-! 从和集与积集的基数界提取局部赋值信息。把多元高度界特化到减一后的素理想重数。 -/

/- P.M16015 -/
section
noncomputable section
namespace Corollaries.SumProduct.FiniteLaw.SumProductRightNegMulLogTheory
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}
/-- 给出 ∑ ω ∈ μ.supp, μ.w ω * F (U ω) 的等价表达式。 -/ theorem suppEq_9 [DecidableEq γ] (μ : FiniteLaw Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.massOf (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [massOf, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]
/-- 化简左端为 ∑ ω ∈ μ.supp, μ.w ω。 -/ theorem suppEq_11 [DecidableEq γ] (μ : FiniteLaw Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.massOf (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (suppEq_9 μ U (fun _ => (1 : ℝ))).symm
/-- 证明 μ.massOf E 非负。 -/ theorem valueNonneg_44 (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hw ω
/-- 证明 μ.w ω ≤ μ.massOf E。 -/ theorem singleLeSumMemFilterLe (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.massOf E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)
/-- 给出 μ.entropyOf X 的等价表达式。 -/ theorem suppEq_2 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.massOf fun ω' => X ω' = X ω) := by
  rw [suppEq_9 μ X (fun x => -Real.log (μ.massOf fun ω' => X ω' = x)), entropyOf]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring
/-- 给出 μ.condEntropy X Y 的等价表达式。 -/ theorem suppEq_3 (μ : FiniteLaw Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.massOf (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.massOf (fun ω' => Y ω' = Y ω)) := by
  rw [condEntropy, suppEq_2, suppEq_2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := singleLeSumMemFilterLe μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := singleLeSumMemFilterLe μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring
/-- 估计 μ.condEntropy X Y 的上界。 -/ theorem suppBound_5 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (hAevalGtElim : ∀ a b, 0 ≤ Q a b) (hQ1Aux : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.condEntropy X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set BinaryPolynomial : α → β → ℝ := fun a b => μ.massOf (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set colEqMemValSubring : β → ℝ := fun b => μ.massOf (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (BinaryPolynomial (X ω) (Y ω) / colEqMemValSubring (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * colEqMemValSubring (Y ω) / BinaryPolynomial (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < BinaryPolynomial (X ω) (Y ω) := lt_of_lt_of_le h0 (singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < colEqMemValSubring (Y ω) := lt_of_lt_of_le h0 (singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * colEqMemValSubring (Y ω) / BinaryPolynomial (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [suppEq_3 μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * colEqMemValSubring (Y ω) / BinaryPolynomial (X ω) (Y ω)) ≤ 1 := by
    rw [suppEq_9 μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * colEqMemValSubring p.2 / BinaryPolynomial p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * colEqMemValSubring p.2)) ?_
    · have he : μ.massOf (fun ω => (X ω, Y ω) = p) = BinaryPolynomial p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (BinaryPolynomial p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (hAevalGtElim _ _) (valueNonneg_44 μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * colEqMemValSubring p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (hAevalGtElim _ _) (valueNonneg_44 μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * colEqMemValSubring b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, colEqMemValSubring b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := hQ1Aux b
          have := valueNonneg_44 μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [suppEq_11, hμ.2]
  linarith
end Corollaries.SumProduct.FiniteLaw.SumProductRightNegMulLogTheory
end
end

/- P.M81364 -/
section
noncomputable section
namespace Corollaries.SumProduct.FiniteLaw.SumPairSumFiberwiseOfMapsToTheory
open Finset Real
open scoped Classical
variable {Ω α G : Type}
/-- 用事件权重定义 arithmeticOrder_8。 -/ def arithmeticOrder_8 (μ : FiniteLaw Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.massOf (fun ω => x ω = g ∧ al ω = a) / μ.massOf (fun ω => al ω = a)
/-- 区分条件成立与否，分段定义 suppImage_3。 -/ def suppImage_3 [Nonempty G] (μ : FiniteLaw Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => arithmeticOrder_8 μ x al g a) h)
  else Classical.arbitrary G
/-- 用差定义 filterAux_10。 -/ def filterAux_10 [Nonempty G] (μ : FiniteLaw Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - arithmeticOrder_8 μ x al (suppImage_3 μ x al a) a
/-- 比较有限和与事件权重。 -/ theorem sumBound_236 {μ : FiniteLaw Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.massOf (fun ω => x ω = g ∧ al ω = a) ≤ μ.massOf (fun ω => al ω = a) := by
  have hmapAux : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.massOf (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold massOf
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to hmapAux _
    _ ≤ μ.massOf (fun ω => al ω = a) := by
        unfold massOf
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩
/-- 给出 μ.massOf E 的等价表达式。 -/ theorem suppEq_25 (μ : FiniteLaw Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.massOf E = ∑ a ∈ μ.supp.image al, μ.massOf (fun ω => E ω ∧ al ω = a) := by
  have hmapAux : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold massOf
  rw [← Finset.sum_fiberwise_of_maps_to hmapAux μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto
variable [Nonempty G] (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (x : Ω → G) (al : Ω → α)
include hμ
omit [Nonempty G] in
/-- 证明 0 ≤ arithmeticOrder_8 μ x al g a 等条件。 -/ theorem valueNonneg_237 (g : G) (a : α) : 0 ≤ arithmeticOrder_8 μ x al g a ∧ arithmeticOrder_8 μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _) (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _), ?_⟩
  have := sumBound_236 hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _)
omit [Nonempty G] in
/-- 以 1 作为有限和的上界。 -/ theorem sumLeOne_5 (T : Finset G) (a : α) : ∑ g ∈ T, arithmeticOrder_8 μ x al g a ≤ 1 := by
  unfold arithmeticOrder_8
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sumBound_236 hμ.1 x al T a) (SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 _)
omit [Nonempty G] in
/-- 证明 arithmeticOrder_8 为正。 -/ theorem valuePos_148 {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < arithmeticOrder_8 μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (SumProductRightNegMulLogTheory.singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (SumProductRightNegMulLogTheory.singleLeSumMemFilterLe μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))
omit hμ in
/-- 以 1 - filterAux_10 μ x al (al ω) 作为左端的上界。 -/ theorem filterBound_10 {ω : Ω} (h : ω ∈ μ.supp) :
    arithmeticOrder_8 μ x al (x ω) (al ω) ≤ 1 - filterAux_10 μ x al (al ω) := by
  have hNeA : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold filterAux_10 suppImage_3
  simp only [hNeA, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => arithmeticOrder_8 μ x al g (al ω)) hNeA)).2 (x ω)
    (mem_image_of_mem x h)
/-- 以 filterAux_10 μ x al (al ω) 作为左端的上界。 -/ theorem filterBound_9 {ω : Ω} (hx : x ω ≠ suppImage_3 μ x al (al ω)) :
    arithmeticOrder_8 μ x al (x ω) (al ω) ≤ filterAux_10 μ x al (al ω) := by
  have := sumLeOne_5 μ hμ x al {x ω, suppImage_3 μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold filterAux_10
  linarith
/-- 将左端的有限和写成右端的事件权重。 -/ theorem suppEqSuppImage (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then filterAux_10 μ x al (al ω) else 0) =
      μ.massOf (fun ω => S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) := by
  rw [SumProductRightNegMulLogTheory.suppEq_9 μ al (fun a => if S a then filterAux_10 μ x al a else 0),
    suppEq_25 μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.massOf (fun ω => al ω = a) = μ.massOf (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) +
        μ.massOf (fun ω => (S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) ∧ al ω = a) := by
      unfold massOf
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = suppImage_3 μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a)
    have hr := SumProductRightNegMulLogTheory.valueNonneg_44 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ suppImage_3 μ x al (al ω)) ∧ al ω = a)
    unfold filterAux_10 arithmeticOrder_8
    rcases eq_or_ne (μ.massOf fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.massOf (fun ω => al ω = a) * (1 - μ.massOf (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) /
          μ.massOf (fun ω => al ω = a)) =
          μ.massOf (fun ω => al ω = a) - μ.massOf (fun ω => x ω = suppImage_3 μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold massOf
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
end Corollaries.SumProduct.FiniteLaw.SumPairSumFiberwiseOfMapsToTheory
end
end

/- P.M79585 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real FiniteLaw.SumProductRightNegMulLogTheory FiniteLaw.SumPairSumFiberwiseOfMapsToTheory
open scoped Classical
/-- 证明权重非负且总和为一。 -/ private theorem suppCond {Ω₁ Ω₂ : Type} {μ₁ : FiniteLaw Ω₁} {μ₂ : FiniteLaw Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) :
    (μ₁.productLaw μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [FiniteLaw.productLaw]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]
/-- 给出有限和的等价表达式。 -/ private theorem suppEq_22 {Ω₁ Ω₂ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [FiniteLaw.productLaw]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
/-- 证明 -Real.log (1 - t) ≤ 2 * t。 -/ private theorem logBound_72 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith
/-- 证明 t ≤ -Real.log (1 - t)。 -/ private theorem tLeLog_2 {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith
/-- 证明 Real.exp (-t) ≤ 1 / t。 -/ private theorem expBound_172 {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])
/-- 区分条件成立与否，分段定义 corollariesSumProduct_3。 -/ private def corollariesSumProduct_3 {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3
section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}
/-- 证明 corollariesSumProduct_3 非负。 -/ private theorem valueNonneg_345 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvAux : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ s g := by
  unfold corollariesSumProduct_3
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)
/-- 以 1 作为有限和的上界。 -/ private theorem sumLeOne_15 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvAux : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold corollariesSumProduct_3
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith
/-- 证明 corollariesSumProduct_3 为正。 -/ private theorem addPos_21 (hδ : δ ≤ 1 / 4) (hvAux : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold corollariesSumProduct_3
  split_ifs with h1 h2 h3 h4 h5 h6Aux
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg
end Kernel
section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}
/-- 证明给定的对数界。 -/ private theorem logBound_670 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvAux : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have l2A : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have expLeNorm : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hLogEq_59 : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold corollariesSumProduct_3
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have hymImpl : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, hymImpl, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := logBound_72              (add_nonneg hu hvAux) (by linarith)
      nlinarith
    · have hymImpl : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, hymImpl, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have hymImpl : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, hymImpl])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [hLogEq_59]
      split_ifs
      nlinarith
    · have hymImpl : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, hymImpl, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [hLogEq_59]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith
end Kernel
/-- 以 ε * (H₁ + H₂) 作为左端的上界。 -/ private theorem logLeAdd_35 {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (hLogEq_49 : L * ε = 7) (hL : 1 ≤ L) (hValueNonneg : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (hValueNonneg_113 : 0 ≤ p₁)
    (hValueNonneg_164 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have expLeNorm : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogEqLogNonneg_111 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have hLe_58 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have e3A : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ hValueNonneg
    nlinarith
  have e4 : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have e5 : p₂ ≤ H₂ := by nlinarith
  have e6 : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have e7A : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith
/-- 化简左端为 μ.massOf E。 -/ private theorem suppEq_16 {Ω : Type} (μ : FiniteLaw Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.massOf E := by
  rw [FiniteLaw.massOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
/-- 给出有限和的等价表达式。 -/ private theorem suppEq_26 {Ω₁ Ω₂ : Type} {μ₁ : FiniteLaw Ω₁} {μ₂ : FiniteLaw Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability)
    (F₁ embAux_3 A₁ : Ω₁ → ℝ) (derivAux_5 F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω *
      (F₁ ω.1 * derivAux_5 ω.2 + embAux_3 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * embAux_3 ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * derivAux_5 b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * embAux_3 a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * embAux_3 a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := suppEq_22 μ₁ μ₂ F₁ derivAux_5
  have e2 := suppEq_22 μ₁ μ₂ embAux_3 F₂
  have e3A := suppEq_22 μ₁ μ₂ A₁ (fun _ => 1)
  have e4 := suppEq_22 μ₁ μ₂ (fun _ => 1) A₂
  have e5 := suppEq_22 μ₁ μ₂ embAux_3 E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at e3A e4
  rw [← e1, ← e2, ← e3A, ← e4, mul_assoc, ← e5, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring
section Side
variable {Ω α G : Type} [Nonempty G] (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ
/-- 以 μ.condEntropy x al 作为左端的上界。 -/ private theorem suppBound_8 (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if filterAux_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0) ≤
      μ.condEntropy x al := by
  rw [suppEq_3 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := valuePos_148 μ hμ x al ha h0
  have hAlgNeZero : 0 ≤ -Real.log (arithmeticOrder_8 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (valueNonneg_237 μ hμ x al _ _).2; linarith
  unfold arithmeticOrder_8 at hc hAlgNeZero
  split_ifs with hE
  · have hcu := filterBound_9 μ hμ x al hE.2
    unfold arithmeticOrder_8 at hcu
    have diffExp := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at diffExp
    nlinarith
  · nlinarith
/-- 以 μ.condEntropy x al 作为左端的上界。 -/ private theorem suppBound_9 :
    δ * ∑ a ∈ μ.supp, μ.w a * (if filterAux_10 μ x al (al a) ≤ δ then 0 else 1) ≤ μ.condEntropy x al := by
  rw [suppEq_3 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := valuePos_148 μ hμ x al ha h0
  have hAlgNeZero : 0 ≤ -Real.log (arithmeticOrder_8 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (valueNonneg_237 μ hμ x al _ _).2; linarith
  have hcmImpl := filterBound_10 μ x al ha
  unfold arithmeticOrder_8 at hc hAlgNeZero hcmImpl
  split_ifs with hF
  · nlinarith
  · have hu1 : filterAux_10 μ x al (al a) < 1 := by linarith
    have h1 := tLeLog_2 hu1
    have h2 := Real.log_le_log hc hcmImpl
    nlinarith
/-- 给出有限和的等价表达式。 -/ private theorem suppEqLog :
    ∑ a ∈ μ.supp, μ.w a * ((if filterAux_10 μ x al (al a) ≤ δ then 2 * filterAux_10 μ x al (al a) else 0) +
      Real.log 3 * (if filterAux_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if filterAux_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0) := by
  have h := suppEqSuppImage μ hμ x al (fun a => filterAux_10 μ x al a ≤ δ)
  rw [← suppEq_16] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if filterAux_10 μ x al (al a) ≤ δ then 2 * filterAux_10 μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if filterAux_10 μ x al (al a) ≤ δ then filterAux_10 μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring
end Side
/-- 证明给定的条件熵界。 -/ private theorem addBound_641 {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (hSubMemPow : ε ≤ 1)
    (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (hH₁ : 0 ≤ μ₁.condEntropy x al) (hH₂ : 0 ≤ μ₂.condEntropy y be)
    (hs : μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε)) :
    (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.condEntropy x al + μ₂.condEntropy y be) := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, hAddEq_8⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have frameAux_24 : 7 ≤ L := by rw [hLdef, le_div_iff₀ hε0]; linarith
  have hLogEq_49 : L * ε = 7 := by rw [hLdef]; field_simp
  have hValueNonneg : 0 < δ := hAddEq_8 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := expBound_172 (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) frameAux_24
    rw [hAddEq_8]; linarith
  have hLe_58 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [hAddEq_8, ← Real.exp_nat_mul]; congr 1; rw [hLdef]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [hAddEq_8, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := expBound_172 (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [hLdef]; field_simp; ring
    linarith
  have hc₁ := valueNonneg_237 μ₁ h₁ x al
  have hc₂ := valueNonneg_237 μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ filterAux_10 μ₁ x al a := fun a => by have := (hc₁ (suppImage_3 μ₁ x al a) a).2; unfold filterAux_10; linarith
  have hvAux : ∀ b, 0 ≤ filterAux_10 μ₂ y be b := fun b => by have := (hc₂ (suppImage_3 μ₂ y be b) b).2; unfold filterAux_10; linarith
  have hw : ∀ ω ∈ (μ₁.productLaw μ₂).supp, 0 < (μ₁.productLaw μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [FiniteLaw.productLaw, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := suppBound_5 (μ₁.productLaw μ₂) (suppCond h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => corollariesSumProduct_3 δ (filterAux_10 μ₁ x al p.1) (filterAux_10 μ₂ y be p.2.1) (suppImage_3 μ₁ x al p.1) (suppImage_3 μ₂ y be p.2.1)
      (fun g => arithmeticOrder_8 μ₁ x al g p.1) (fun h => arithmeticOrder_8 μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => valueNonneg_345 hδ1 (hu _) (hvAux _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => sumLeOne_15 hδ1 (hu _) (hvAux _) (fun g => (hc₁ g _).1)
      (fun T => sumLeOne_5 μ₁ h₁ x al T _) (fun T => sumLeOne_5 μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, hw2Aux⟩ := hw ω hω hpos
      exact addPos_21 hδ1 (hvAux _) (valuePos_148 μ₁ h₁ x al h1 hw1) (valuePos_148 μ₂ h₂ y be h2 hw2Aux)
        (fun hNeA => filterBound_9 μ₁ h₁ x al hNeA))
  obtain ⟨embAux_3, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (arithmeticOrder_8 μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨derivAux_5, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (arithmeticOrder_8 μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if filterAux_10 μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if filterAux_10 μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, hCoeffMemBd⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if filterAux_10 μ₁ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, monic35⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if filterAux_10 μ₂ y be (be b) ≤ δ ∧ y b ≠ suppImage_3 μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if filterAux_10 μ₁ x al (al a) ≤ δ then 2 * filterAux_10 μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if filterAux_10 μ₂ y be (be b) ≤ δ then 2 * filterAux_10 μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.productLaw μ₂).w ω *
      (F₁ ω.1 * derivAux_5 ω.2 + embAux_3 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * embAux_3 ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((suppCond h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, hw2Aux⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := logBound_670 hδ1 (hu _) (hvAux _) (valuePos_148 μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (valuePos_148 μ₂ h₂ y be h2 hw2Aux) (hc₂ _ _).2 (fun hNeA => filterBound_9 μ₁ h₁ x al hNeA)
      (δ := δ) (m₁ := suppImage_3 μ₁ x al (al ω.1)) (m₂ := suppImage_3 μ₂ y be (be ω.2)) (u := filterAux_10 μ₁ x al (al ω.1))
      (v := filterAux_10 μ₂ y be (be ω.2)) (c₁ := fun g => arithmeticOrder_8 μ₁ x al g (al ω.1))
      (c₂ := fun h => arithmeticOrder_8 μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hCoeffMemBd monic35 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [suppEq_26 h₁ h₂]
    have hp₁ := suppBound_8 μ₁ h₁ x al hAddEq_8
    have hp₂ := suppBound_8 μ₂ h₂ y be hAddEq_8
    have hq₁ := suppBound_9 (δ := δ) μ₁ h₁ x al
    have hq₂ := suppBound_9 (δ := δ) μ₂ h₂ y be
    have hSupp_7 := suppEqLog (δ := δ) μ₁ h₁ x al
    have hSupp_8 := suppEqLog (δ := δ) μ₂ h₂ y be
    have hSuppEqEq_5 := (suppEq_3 μ₁ h₁.1 x al).symm
    have hSuppEqEq := (suppEq_3 μ₂ h₂.1 y be).symm
    have hValueNonneg_113 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [hCoeffMemBd]; dsimp only; split_ifs <;> norm_num)
    have hValueNonneg_164 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [monic35]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hCoeffMemBd monic35 hA₁ hA₂
    unfold arithmeticOrder_8 at *
    rw [hSupp_7, hSupp_8, hSuppEqEq_5, hSuppEqEq]
    have key := logLeAdd_35 hLogEq_49 (by linarith) hValueNonneg (by linarith) hδ2 hH₁ hH₂ (hLe_58 ▸ hs) hp₁ hp₂ hq₁ hq₂
      hValueNonneg_113 hValueNonneg_164
    linarith
/-- 证明条件 MatrixCondCond_22。 -/ theorem hmonoAux : MatrixCondCond_22 := by
  intro IdealIsAdicCompleteCond ε hε0 hSubMemPow Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (IdealIsAdicCompleteCond (μ₁.productLaw μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (suppCond h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (addBound_641 hε0 hSubMemPow μ₁ μ₂ x al y be h₁ h₂ (IdealIsAdicCompleteCond μ₁ x al al h₁).1 (IdealIsAdicCompleteCond μ₂ y be be h₂).1 hs)
end Corollaries.SumProduct
end
end

/- P.M93584 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Corollaries.SumProduct
open scoped Classical
/-- 用有限和定义 valuationEqNormFinrank。 -/ noncomputable def valuationEqNormFinrank {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (x - 1)), (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux_4 {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : Exceptional e (v ∘ ι)) : Exceptional E v := by
  obtain ⟨H, hH0, ⟨hdegAux, hcoefA⟩, htRank⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply hH0
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (hdegAux.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact hcoefA.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact htRank
/-- 证明 logNorm q 非负。 -/ private theorem logNonneg_3 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ logNorm q :=
  Real.log_natCast_nonneg _
/-- 估计 valuationEqNormFinrank S Δ x 的上界。 -/ private theorem normFinrankBound_5 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    valuationEqNormFinrank S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K / 3 := by
  calc valuationEqNormFinrank S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (logNonneg_3 q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring
/-- 证明 affineHeight x 非负。 -/ private theorem affineHeightNonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ affineHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)
/-- 给出 signedOrder q (x / y) 的等价表达式。 -/ private theorem valuationEqEq_2 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : signedOrder q (x / y) = signedOrder q x - signedOrder q y := by
  unfold signedOrder
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring
/-- 以 B 作为有限和的上界。 -/ private theorem univLeB_2 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hv0Aux : ∀ i, v i ≠ 0) (hvSImpl : ∀ i, ∀ q ∉ S, signedOrder q (v i) = 0)
    (hexc : ¬ Exceptional E v) (honeA : ∀ j : Fin k, v j.succ ≠ 1) (hs : affineHeight (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => affineHeight (v j.succ) ≤ T), valuationEqNormFinrank S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => affineHeight (v j.succ) ≤ T) with hJA
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have hJLeLog : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := hunits #J hJLeLog (v 0) u (hv0Aux 0) (fun i => ⟨hv0Aux _, honeA _⟩)
    (fun q hq => ⟨hvSImpl 0 q hq, fun i => hvSImpl _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => hexc (exceptionalAux_4 hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (logNonneg_3 q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * signedOrder q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (honeA _)
  have h3Aux : (Δ q : ℝ) ≤ 3 * (signedOrder q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (logNonneg_3 q)
  exact le_max_of_le_right (by linarith)
/-- 估计有限和的上界。 -/ private theorem succLeExceptional {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (kAux : 0 ≤ ρ) (hρ : ∀ x, valuationEqNormFinrank S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (hv0Aux : ∀ i, v i ≠ 0) (hvSImpl : ∀ i, ∀ q ∉ S, signedOrder q (v i) = 0) :
    ∑ j : Fin k, valuationEqNormFinrank S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, affineHeight (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (affineHeightNonneg _) hT.le
  have hi0Aux : 0 ≤ (if Exceptional E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have listHeightLog : 0 ≤ affineHeight (v 0) / T := div_nonneg (affineHeightNonneg _) hT.le
  have sqrt22 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) kAux) (by norm_num)
  have hLe_69 : 0 ≤ ρ / 3 := by linarith
  by_cases hUnivGtGood : Exceptional E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < affineHeight (v 0)
  · have hallAux : ∑ j : Fin k, valuationEqNormFinrank S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => valuationEqNormFinrank S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight (v 0) / T := by
      rcases hUnivGtGood with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < affineHeight (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 sqrt22, mul_nonneg hLe_69 hnn]
  · push Not at hUnivGtGood
    obtain ⟨hexc, honeA, hs⟩ := hUnivGtGood
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => affineHeight (v j.succ) ≤ T)]
    have h1 := univLeB_2 S Δ k E T B hunits v hv0Aux hvSImpl hexc honeA hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ affineHeight (v j.succ) ≤ T),
        valuationEqNormFinrank S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg hLe_69 (div_nonneg (affineHeightNonneg _) hT.le))
      have : 1 < affineHeight (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc valuationEqNormFinrank S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (affineHeight (v j.succ) / T) := le_mul_of_one_le_right hLe_69 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if Exceptional E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + affineHeight (v 0) / T) :=
      mul_nonneg sqrt22 (by linarith)
    linarith
/-- 证明给定的赋值界。 -/ theorem sumLeAffineHeight {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (hValEqEq_27 : ∀ c ∈ Γ, ∀ q ∉ S, signedOrder q c = signedOrder q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (hspecA : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => Exceptional E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (hunits : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
      ¬ Exceptional E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, affineHeight (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have hne0 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have hMultisetEqNatDegree_2 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have hNatDegreeEqBy_3 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have hAevalGtElim : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (hne0 c hc) hc0
  have hAddLeS : ∀ x ∈ Q, ∀ q ∉ S, signedOrder q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [valuationEqEq_2 q (hne0 c hc) hc0, hValEqEq_27 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with hXEq_2
  have hN : 1 ≤ N := hR₀.trans hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hEmb_4 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hCardEqCardFilterLe : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [hMultisetEqNatDegree_2]
  have kAux : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (logNonneg_3 q))
      (Nat.cast_nonneg _)
  have hLe_69 : ∀ x, valuationEqNormFinrank S Δ x ≤ ρ / 3 := fun x => hρ ▸ normFinrankBound_5 S Δ x
  have hAlgebraMapBound_9 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, hMultisetEqNatDegree_2, hNatDegreeEqBy_3, nsmul_eq_mul]
    simp
  have hexc : (#(P.filter fun u => Exceptional E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := hspecA (fun _ => Q) N hN (fun _ => hMultisetEqNatDegree_2.ge)
    rw [← hP, hCardEqCardFilterLe, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this hNpos
  have honeA : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have hptAux := Finset.sum_le_sum fun v (hvAux : v ∈ P) =>
    succLeExceptional S Δ k E ρ T B kAux hLe_69 hT hB hunits v
      (fun i => hAevalGtElim _ (Fintype.mem_piFinset.1 hvAux i)) (fun i => hAddLeS _ (Fintype.mem_piFinset.1 hvAux i))
  set G := ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀) with hG
  set HsA := ∑ c ∈ Γ, affineHeight (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, valuationEqNormFinrank S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [hAlgebraMapBound_9, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) = #(P.filter fun u => Exceptional E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hAlgebraMapBound_9 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3A : ∑ v ∈ P, affineHeight (v 0) = (N : ℝ) ^ k * HsA := hAlgebraMapBound_9 affineHeight 0
  have e4 : ∑ v ∈ P, ∑ j : Fin k, affineHeight (v j.succ) / T = k * ((N : ℝ) ^ k * HsA) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hAlgebraMapBound_9 (fun x => affineHeight x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if Exceptional E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + affineHeight (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, affineHeight (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if Exceptional E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, affineHeight (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, affineHeight (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, e3A, e4, hCardEqCardFilterLe] at hptAux
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) kAux) (by norm_num)
  have integerAux_15 : 0 < (N : ℝ) ^ k := pow_pos hNpos k
  have hSumNonnegEq_6 : 0 ≤ HsA := Finset.sum_nonneg fun c _ => affineHeightNonneg _
  have hm1 := mul_le_mul_of_nonneg_left hexc ha
  have hm2Aux := mul_le_mul_of_nonneg_left honeA (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) integerAux_15.le))
  have step1A : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * HsA) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * HsA / T) + ρ / 3 * (k * ((N : ℝ) ^ k * HsA) / T) =
        2 * k * ρ / (3 * T) * HsA * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, hm2Aux, hT', hB']
  have step2Impl := le_of_mul_le_mul_right step1A integerAux_15
  have hValueEqZero_19 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hEmb_4 (by exact_mod_cast hR)) ha
  have hdivAux : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (HsA / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (HsA / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * HsA - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hNpos.le
  linarith
/-- 证明 κ 所需的性质。 -/ theorem normFinrankLeCls {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (hNeA : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * logNorm q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have hcountA : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (hNeA Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => valuationEqNormFinrank S Δ (c / c₀))]
    simp only [valuationEqNormFinrank, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * logNorm q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * logNorm q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, valuationEqNormFinrank S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [hcountA Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
end Corollaries.SumProduct.SumPiFinsetApplyMapOrderEmbOfFinTheory
end
end

/- P.M65215 -/
section
noncomputable section
namespace Corollaries.SumProduct.IseqvMuTheory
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
/-- 证明给定的条件熵界。 -/ theorem liftLeLog (hE : EntropyRules) {ε κ K₁ mvP61 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RefinementState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muAux : (0 : K) ∉ C) (hst : σ.TerminalState P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (hscAux : σ.SeparatedAt B C q Δ m K₁ κ₁)
    (hy : (σ.tripleLaw B C).condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) ≤ mvP61) :
    (σ.tripleLaw B C).condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logAux_77 K₁ + (logAux_77 K₁ + mvP61) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨hAdjoinEq_2, hMu_3, hMu_5, iooCarrier_4, hMu_4⟩ := hV
  obtain ⟨hΔ, hm, hexpAux, -⟩ := hscAux
  have hμ : (σ.tripleLaw B C).IsProbability := matrixAux_213 _ (hMu_3.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.tripleLaw B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [RefinementState.tripleLaw, FiniteLaw.uniformLaw, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, analyticAtEqEval]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have hMu : ∀ x q', q' ≠ q → localBalls P n' x q' = localBalls P σ.n x q' := by
    intro x q' hNeA
    simp only [localBalls, hn', Function.update_of_ne hNeA]
  have hLiftEq_10 : ∀ x, localBalls P n' x q = addSubgroupAux_21 q (σ.n q + lift Δ) x := by
    intro x
    rw [addSubgroupEq_5 q n' x hq]
    simp [hn', addSubgroupAux_21]
  have hres' : ∀ a a', localBalls P n' a = localBalls P n' a' →
      localBalls P σ.n a = localBalls P σ.n a' ∧ a - a' ∈ addSubgroupAux_16 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ addSubgroupAux_16 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [hLiftEq_10, hLiftEq_10, subIff_38] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases hNeA : q' = q
    · subst hNeA
      rw [addSubgroupIff_5 q' σ.n a a' hq]
      exact addSubgroupBound q' (by omega) hq'
    · rw [← hMu a q' hNeA, ← hMu a' q' hNeA, h]
  have hMu_2 : ∀ a a', localBalls P σ.n a = localBalls P σ.n a' →
      addSubgroupAux_21 q (σ.n q + lift Δ) a = addSubgroupAux_21 q (σ.n q + lift Δ) a' → localBalls P n' a = localBalls P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases hNeA : q' = q
    · subst hNeA
      rw [hLiftEq_10, hLiftEq_10, h2]
    · rw [hMu a q' hNeA, hMu a' q' hNeA, h1]
  let integerAux_28 : K × K → ℤ × Set K := fun p =>
    (exLogCard q m Δ p.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ exLogCard q m Δ c = exLogCard q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ integerAux_28 p = integerAux_28 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : RefinementState K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : RefinementState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have hVal : RefinementState.IsAdmissible P A C τ₁ := by
    refine ⟨hAdjoinEq_2, hMu_3, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨hMu_5 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz hmuImpl
      refine ⟨iooCarrier_4 a ha a' ha' c hc c' hc' hz hmuImpl.1, ?_⟩
      show (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ c) (a * c)) =
        (exLogCard q m Δ c', addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ c') (a' * c'))
      rw [hmuImpl.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := hres' a a' h
      refine ⟨hMu_4 a ha a' ha' c hc h1, ?_⟩
      show (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ c) (a * c)) =
        (exLogCard q m Δ c, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => muAux (h0 ▸ hc)
      have := mulMemAddSubgroup q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((subIff_38 _ _ _ _).2 ?_)
      exact addSubgroupBound q (by linarith [valuationEqBound_2 q m hΔ c]) this
  have hstepA : RefinementState.RefinementPair P A C σ τ₁ τ₂ := by
    refine ⟨hVal, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases hNeA : q' = q
      · subst hNeA
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne hNeA]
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
  have hLogNonneg_2 : σ.sumProductEntropy P B C - τ₁.sumProductEntropy P B C ≤ mvP61 + logAux_77 K₁ := by
    have hl1Aux : σ.sumProductEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have hl2Aux : τ₁.sumProductEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P n' ω.1)) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := subBound_49 hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, localBalls P n' ω.1)) (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show addSubgroupAux_21 q _ ω.1 = addSubgroupAux_21 q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Aux, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, localBalls P n' ω.1) = (ω'.1 + ω'.2.1, localBalls P n' ω'.1)
        rw [h11Aux, hMu_2 _ _ h12 h2])
    have coreAux_50 : μ.condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) ≤
        μ.condEntropy (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11Aux, -⟩ := Prod.mk.inj h1
        show addSubgroupAux_21 q _ ω.1 = addSubgroupAux_21 q _ ω'.1
        have h2' : addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1 = addSubgroupAux_21 q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [subIff_38] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination h11Aux
        rw [e]
        exact neg_mem h2'
    have coreAux_20 := (hE μ (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨h11Aux, h12⟩ := Prod.mk.inj h
        show localBalls P σ.n ω.2.1 = localBalls P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [addSubgroupIff_5 q' σ.n _ _ hq']
          have := (addSubgroupIff_5 q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination h11Aux
          rw [e]
          exact neg_mem this
        · simp [localBalls, hq'])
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
  have hSphereMem : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logAux_77 K₁ ≤
      σ.remainingEntropy P B C - τ₁.remainingEntropy P B C := by
    have hp1 : σ.remainingEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.remainingEntropy P B C = μ.condEntropy (fun ω => ω.1) (fun ω => localBalls P n' ω.1) +
        μ.condEntropy (fun ω => ω.2.1) (fun ω => localBalls P n' ω.2.1) +
        μ.condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) (fun ω => localBalls P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hres' _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) (fun ω => localBalls P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (hres' _ _ h).1)
    have sgAux2 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have decayLog := subBound_36 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have hr2Aux : integerAux_28 (ω.1, ω.2.2) = integerAux_28 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), integerAux_28 (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), integerAux_28 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, hr2Aux])
    have liftExistsNatGe : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.condEntropy (fun ω => exLogCard q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      corollariesSumProductLe hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : exLogCard q m Δ ω.2.2 = exLogCard q m Δ ω'.2.2 := h2
        have hValEq_11 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (exLogCard q m Δ ω'.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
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
  have hMvPolyNonneg_2 : 0 ≤ mvP61 :=
    le_trans (hE μ (fun ω => addSubgroupAux_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => localBalls P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.remainingEntropy P B C < σ.remainingEntropy P B C
  · have hc : ¬ (σ.sumProductEntropy P B C - τ₁.sumProductEntropy P B C ≤ ε * (σ.remainingEntropy P B C - τ₁.remainingEntropy P B C)) :=
      fun h => absoluteValueAux_14 ⟨hstepA, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left hSphereMem hε.le
    have h2 : μ.condEntropy (fun ω => (exLogCard q m Δ ω.2.2, addSubgroupAux_21 q (σ.n q + lift Δ + exLogCard q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logAux_77 K₁ < (logAux_77 K₁ + mvP61) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (logAux_77 K₁ + mvP61) / ε := div_nonneg (by linarith) hε.le
    linarith
end Corollaries.SumProduct.IseqvMuTheory
end
end

/- P.M82655 -/
section
noncomputable section
namespace Corollaries.SumProduct.ImageUncurryProdAddMemAddTheory
open Finset Real NumberField
open scoped Pointwise Classical
variable {K : Type} [Field K]
/-- 取值为 B.image w.embedding。 -/ def imageEmbedding_2 (w : InfinitePlace K) (B : Finset K) : Finset ℂ := B.image w.embedding
/-- 用商定义 elimAux_67。 -/ def elimAux_67 (B : Finset K) : ℂ → ℝ := fun _ => 1 / #B
/-- 用积定义 imageEmbedding。 -/ def imageEmbedding (w : InfinitePlace K) (A C : Finset K) : Finset ℂ :=
  (A ×ˢ C).image fun p => w.embedding (p.1 * p.2)
/-- 用商定义 filterEmbedding。 -/ def filterEmbedding (w : InfinitePlace K) (A C : Finset K) : ℂ → ℝ := fun y =>
  (#((A ×ˢ C).filter fun p => w.embedding (p.1 * p.2) = y) : ℝ) / (#A * #C)
/-- 用积定义 imageEmbeddingFilterEmbedding。 -/ def imageEmbeddingFilterEmbedding (θ : ℝ) (A B C : Finset K) (w : InfinitePlace K) (a b c : K) : Set ℤ :=
  Set.image2 (· - ·) (sizesAux (imageEmbedding w A C) (filterEmbedding w A C) θ (w.embedding (a * c)))
    (sizesAux (imageEmbedding_2 w B) (elimAux_67 B) θ (w.embedding b))
/-- 规定 ⌊Real.logb 2 (w c)⌋ 属于右端集合。 -/ def InfinitePlaceLogbCond (θ : ℝ) (A B C : Finset K) (a b c : K) : Prop :=
  ∀ w : InfinitePlace K, ⌊Real.logb 2 (w c)⌋ ∈ imageEmbeddingFilterEmbedding θ A B C w a b c
/-- 证明集合的有限性。 -/ theorem powStrictBound_41 (d : ℝ) : {l : ℤ | (2 : ℝ) ^ l < d ∧ d ≤ (2 : ℝ) ^ (l + 5)}.Finite := by
  rcases le_or_gt d 0 with hd | hd
  · convert Set.finite_empty using 1
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, -⟩
    exact absurd (h.trans_le hd) (not_lt.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) l).le)
  · obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hd (by norm_num : (1 : ℝ) < 2)
    refine (Set.finite_Icc (n - 4) n).subset ?_
    rintro l ⟨h1, h2⟩
    have a1 : l < n + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_le hn2)
    have a2 : n < l + 5 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hn1.trans_le h2)
    exact ⟨by omega, by omega⟩
/-- 证明集合的有限性。 -/ theorem finiteToSetBiUnion (X : Finset ℂ) (ν : ℂ → ℝ) {θ : ℝ} (hθ : 0 < θ) {x : ℂ} (hx : x ∈ X)
    (hν : ∀ y ∈ X, 0 < ν y) : (sizesAux X ν θ x).Finite := by
  refine (X.finite_toSet.biUnion fun y _ => powStrictBound_41 ‖y - x‖).subset ?_
  intro l hl
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
  by_contra h
  simp only [not_exists, not_and] at h
  have heq : X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ l) = X.filter (fun y => ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h1⟩
      exact ⟨hy, h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · rintro ⟨hy, h1⟩
      exact ⟨hy, not_lt.1 fun h2 => h y hy ⟨h2, h1⟩⟩
  have hpos : 0 < ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y :=
    Finset.sum_pos (fun y hy => hν y (Finset.mem_filter.1 hy).1)
      ⟨x, Finset.mem_filter.2 ⟨hx, by rw [sub_self, norm_zero]; positivity⟩⟩
  have hl' : ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤
      (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y := hl
  rw [heq] at hl'
  nlinarith [mul_pos hθ hpos]
/-- 证明 1 / (N : ℝ) ≤ elimAux_67 B y。 -/ theorem elimBound_21 {w : InfinitePlace K} {B : Finset K} {N : ℕ} (hBN : #B ≤ N) :
    ∀ y ∈ imageEmbedding_2 w B, 1 / (N : ℝ) ≤ elimAux_67 B y := by
  intro y hy
  obtain ⟨b, hb, -⟩ := Finset.mem_image.1 hy
  have : (0 : ℝ) < #B := by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
  exact one_div_le_one_div_of_le this (by exact_mod_cast hBN)
/-- 以 1 作为有限和的上界。 -/ theorem imageEmbeddingLeOne (w : InfinitePlace K) (B : Finset K) : ∑ y ∈ imageEmbedding_2 w B, elimAux_67 B y ≤ 1 := by
  simp only [elimAux_67, Finset.sum_const, nsmul_eq_mul, imageEmbedding_2]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
    rw [mul_one_div, div_le_one this]
    exact_mod_cast Finset.card_image_le
/-- 估计 1 / (N : ℝ) ^ 2 的上界。 -/ theorem powLeFilterEmbedding {w : InfinitePlace K} {A C : Finset K} {N : ℕ} (hAN : #A ≤ N) (hCNImpl : #C ≤ N) :
    ∀ y ∈ imageEmbedding w A C, 1 / (N : ℝ) ^ 2 ≤ filterEmbedding w A C y := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
  have h1 : 1 ≤ #((A ×ˢ C).filter fun q => w.embedding (q.1 * q.2) = w.embedding (p.1 * p.2)) :=
    Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.1 hp
  have hA : (0 : ℝ) < #A := by exact_mod_cast Finset.card_pos.2 ⟨_, ha⟩
  have hC : (0 : ℝ) < #C := by exact_mod_cast Finset.card_pos.2 ⟨_, hc⟩
  have hAC : (#A : ℝ) * #C ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast hAN) (by exact_mod_cast hCNImpl) hC.le (by positivity)
  calc 1 / (N : ℝ) ^ 2 ≤ 1 / (#A * #C) := one_div_le_one_div_of_le (by positivity) hAC
    _ ≤ filterEmbedding w A C (w.embedding (p.1 * p.2)) := by
      unfold filterEmbedding
      gcongr
      exact_mod_cast h1
/-- 以 1 作为有限和的上界。 -/ theorem imageEmbeddingLeOne_2 (w : InfinitePlace K) (A C : Finset K) :
    ∑ y ∈ imageEmbedding w A C, filterEmbedding w A C y ≤ 1 := by
  unfold filterEmbedding imageEmbedding
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h := Finset.card_eq_sum_card_image (fun p : K × K => w.embedding (p.1 * p.2)) (A ×ˢ C)
  rw [← h, Finset.card_product, Nat.cast_mul]
  exact div_self_le_one _
/-- 证明所列各项对数条件。 -/ theorem ncardLeLog_2 (hD : NcardLogCond_2) (θ : ℝ) (hθ : 0 < θ) (hIcoMem : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCNImpl : #C ≤ N) (w : InfinitePlace K)
    {a b c : K} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    (imageEmbeddingFilterEmbedding θ A B C w a b c).Finite ∧
      ((imageEmbeddingFilterEmbedding θ A B C w a b c).ncard : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := by
  have hN : 1 ≤ N := (Finset.card_pos.2 ⟨a, ha⟩).trans_le hAN
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2, -⟩ := hD θ N (imageEmbedding_2 w B) (imageEmbedding w A C) (elimAux_67 B) (filterEmbedding w A C) hθ hIcoMem hN
    (elimBound_21 hBN) (powLeFilterEmbedding hAN hCNImpl) (imageEmbeddingLeOne w B) (imageEmbeddingLeOne_2 w A C)
  have hx1 : w.embedding b ∈ imageEmbedding_2 w B := Finset.mem_image_of_mem _ hb
  have hx2 : w.embedding (a * c) ∈ imageEmbedding w A C :=
    Finset.mem_image.2 ⟨(a, c), Finset.mem_product.2 ⟨ha, hc⟩, rfl⟩
  have hNormEqLtOfLeOfLt_3 : ∀ y ∈ imageEmbedding_2 w B, 0 < elimAux_67 B y := fun y hy =>
    lt_of_lt_of_le (by positivity) (elimBound_21 hBN y hy)
  have hExpEq_7 : ∀ y ∈ imageEmbedding w A C, 0 < filterEmbedding w A C y := fun y hy =>
    lt_of_lt_of_le (by positivity) (powLeFilterEmbedding hAN hCNImpl y hy)
  have hMap_2 := finiteToSetBiUnion _ _ hθ hx2 hExpEq_7
  have hF1Aux := finiteToSetBiUnion _ _ hθ hx1 hNormEqLtOfLeOfLt_3
  have diffExp : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine ⟨hMap_2.image2 _ hF1Aux, ?_⟩
  have hcard : (imageEmbeddingFilterEmbedding θ A B C w a b c).ncard ≤
      (sizesAux (imageEmbedding w A C) (filterEmbedding w A C) θ (w.embedding (a * c))).ncard *
        (sizesAux (imageEmbedding_2 w B) (elimAux_67 B) θ (w.embedding b)).ncard := by
    unfold imageEmbeddingFilterEmbedding
    rw [← Set.image_uncurry_prod, ← Set.ncard_prod]
    exact Set.ncard_image_le (hMap_2.prod hF1Aux)
  calc ((imageEmbeddingFilterEmbedding θ A B C w a b c).ncard : ℝ)
      ≤ ((sizesAux (imageEmbedding w A C) (filterEmbedding w A C) θ (w.embedding (a * c))).ncard : ℝ) *
        (sizesAux (imageEmbedding_2 w B) (elimAux_67 B) θ (w.embedding b)).ncard := by exact_mod_cast hcard
    _ ≤ (10 * Real.log N / θ) * (5 * Real.log N / θ) :=
      mul_le_mul (h2 _ hx2) (h1 _ hx1) (by positivity) (by positivity)
    _ = 50 * Real.log N ^ 2 / θ ^ 2 := by field_simp; ring
/-- 给出 (FiniteLaw.uniformLaw s).massOf E 的等价表达式。 -/ theorem matrixEqFilter {Ω : Type} (s : Finset Ω) (E : Ω → Prop) :
    (FiniteLaw.uniformLaw s).massOf E = (#(s.filter E) : ℝ) / #s := by
  simp [FiniteLaw.massOf, FiniteLaw.uniformLaw, Finset.sum_const, div_eq_mul_inv]
/-- 将左端的基数写成右端的有限和。 -/ theorem filterEq_55 {α : Type} (A B C : Finset α) (Q : α → α → α → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => Q ω.1 ω.2.1 ω.2.2) =
      ∑ c ∈ C, #((A ×ˢ B).filter fun p => Q p.1 p.2 c) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : α × α × α => ω.2.2) (t := C)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.card_nbij' (fun ω => (ω.1, ω.2.1)) (fun p => (p.1, p.2, c)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      obtain ⟨⟨⟨ha, hb, -⟩, hQ⟩, rfl⟩ := h
      exact ⟨⟨ha, hb⟩, hQ⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1, h.1.2, hc⟩, h.2⟩, trivial⟩
    · rintro ⟨a, b, c'⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    · rintro ⟨a, b⟩ -
      rfl
  · intro ω hω
    exact (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_filter.1 hω).1).2).2
/-- 估计基数的上界。 -/ theorem filterLeLog_5 (hD : NcardLogCond_2) {θ : ℝ} (hθ : 0 < θ) (hIcoMem : θ < 1 / 4) (A B C : Finset K) {N : ℕ}
    (hN : 1 ≤ N) (hAN : #A ≤ N) (hBN : #B ≤ N) (hCNImpl : #C ≤ N) (w : InfinitePlace K) {c : K} (hc : c ∈ C)
    (hc0 : c ≠ 0) (s : K) :
    (#((A ×ˢ B).filter fun p => p.1 + p.2 = s ∧ ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w p.1 p.2 c) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ))) := by
  obtain ⟨-, -, h3⟩ := hD θ N (imageEmbedding_2 w B) (imageEmbedding w A C) (elimAux_67 B) (filterEmbedding w A C) hθ hIcoMem hN
    (elimBound_21 hBN) (powLeFilterEmbedding hAN hCNImpl) (imageEmbeddingLeOne w B) (imageEmbeddingLeOne_2 w A C)
  refine le_trans ?_ (h3 (w.embedding s) (w.embedding c) ((map_ne_zero _).2 hc0))
  have hsub : ∀ p : K × K, p.1 + p.2 = s → w.embedding s - w.embedding p.1 = w.embedding p.2 := by
    intro p hp; rw [← hp, map_add]; ring
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : K × K => w.embedding p.1) (fun (p : K × K) hp => by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hs, hUnivGtGood⟩ := hp
    refine ⟨Finset.mem_image.2 ⟨w.embedding p.2, Finset.mem_image_of_mem _ hb, ?_⟩, ?_, ?_⟩
    · rw [← hs, map_add]; ring
    · exact Finset.mem_image.2 ⟨(p.1, c), Finset.mem_product.2 ⟨ha, hc⟩, map_mul _ _ _⟩
    · rw [InfinitePlace.norm_embedding_eq, ← map_mul w.embedding, hsub p hs]
      exact hUnivGtGood)
    (fun (p : K × K) hp (q : K × K) hq hpq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      have h1 : p.1 = q.1 := w.embedding.injective hpq
      have h2 : p.2 = q.2 := by
        have := hp.2.1.trans hq.2.1.symm
        rw [h1] at this
        exact add_left_cancel this
      exact Prod.ext h1 h2)
/-- 证明给定的对数界。 -/ theorem matrixLeCard_13 [NumberField K] (hD : NcardLogCond_2) (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (hIcoMem : θ < 1 / 4)
    (A B C : Finset K) (N : ℕ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hC0Aux : (0 : K) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (hCNImpl : #C ≤ N) (hsum : (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η))
    (realAux_115 : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4)) :
    (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => ¬ InfinitePlaceLogbCond θ A B C ω.1 ω.2.1 ω.2.2) ≤
      (Fintype.card (InfinitePlace K) + 1) * (N : ℝ) ^ (-(η / 4)) := by
  have hN : 1 ≤ N := (Finset.card_pos.2 hA).trans_le hAN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0Aux : (0 : ℝ) < N := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (N : ℝ) ^ (η / 4) := ⟨_, rfl⟩
  have hQ1Aux : 1 ≤ Q := hQ ▸ Real.one_le_rpow hn (by positivity)
  have hAevalGtElim : 0 < Q := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Q * Q := ⟨_, rfl⟩
  have hT0Aux : 0 < T := hT ▸ mul_pos hAevalGtElim hAevalGtElim
  have hTT : (N : ℝ) ^ η = T * T := by
    rw [hT, hQ, ← Real.rpow_add hn0Aux, ← Real.rpow_add hn0Aux]; ring_nf
  have hCardEqBy_17 : (N : ℝ) ^ (-η) = (T * T)⁻¹ := by rw [Real.rpow_neg hn0Aux.le, hTT]
  have hPowEqRpowNeg : (N : ℝ) ^ (-(η / 4)) = Q⁻¹ := by rw [Real.rpow_neg hn0Aux.le, hQ]
  have hD' : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ Q := hQ ▸ realAux_115
  obtain ⟨R, hR⟩ : ∃ R : K → ℕ, R = fun s => #((A ×ˢ B).filter fun p => p.1 + p.2 = s) := ⟨_, rfl⟩
  have finsuppSingle_53 : (#((A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T) : ℝ) ≤ #A * #B * T⁻¹ := by
    set P := (A ×ˢ B).filter fun p => (R (p.1 + p.2) : ℝ) ≤ T with hP
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) P
    have h1 : (#P : ℝ) ≤ #(P.image fun p : K × K => p.1 + p.2) * T := by
      rw [h, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      refine le_trans ?_ (Finset.mem_filter.1 hp).2
      rw [hR]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h2 : #(P.image fun p : K × K => p.1 + p.2) ≤ #(A + B) := by
      refine Finset.card_le_card fun s hs => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      exact Finset.add_mem_add this.1 this.2
    calc (#P : ℝ) ≤ #(A + B) * T := h1.trans (by gcongr)
      _ ≤ #A * #B * (T * T)⁻¹ * T := by rw [← hCardEqBy_17]; exact mul_le_mul_of_nonneg_right hsum hT0Aux.le
      _ = #A * #B * T⁻¹ := by field_simp
  have exp151 : ∀ c ∈ C, ∀ w : InfinitePlace K,
      (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
        ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w p.1 p.2 c) : ℝ) ≤ #A * #B * Q⁻¹ := by
    intro c hc w
    have hc0 : c ≠ 0 := fun h => hC0Aux (h ▸ hc)
    set L := (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
      ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w p.1 p.2 c with hL
    have h := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) L
    have htermA : ∀ s ∈ L.image (fun p : K × K => p.1 + p.2),
        (#(L.filter fun p => p.1 + p.2 = s) : ℝ) ≤ R s * Q⁻¹ := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have hTR : T < R (p.1 + p.2) := (Finset.mem_filter.1 hp).2.1
      have hsub : L.filter (fun q => q.1 + q.2 = p.1 + p.2) ⊆ (A ×ˢ B).filter fun q => q.1 + q.2 = p.1 + p.2 ∧
          ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w q.1 q.2 c := by
        intro q hq
        simp only [hL, Finset.mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2, hq.1.2.2⟩
      calc (#(L.filter fun q => q.1 + q.2 = p.1 + p.2) : ℝ) ≤ Q :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub)
              ((filterLeLog_5 hD hθ hIcoMem A B C hN hAN hBN hCNImpl w hc hc0 _).trans hD')
        _ ≤ R (p.1 + p.2) * Q⁻¹ := by
            rw [le_mul_inv_iff₀ hAevalGtElim, ← hT]; exact hTR.le
    have hMinEqCard : ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) ≤ #A * #B := by
      have h2 := Finset.card_eq_sum_card_image (fun p : K × K => p.1 + p.2) (A ×ˢ B)
      calc ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)
          ≤ ∑ s ∈ (A ×ˢ B).image (fun p : K × K => p.1 + p.2), (R s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.filter_subset _ _))
              (fun _ _ _ => by positivity)
        _ = #A * #B := by rw [← Nat.cast_mul, ← Finset.card_product, h2, Nat.cast_sum, hR]
    calc (#L : ℝ) = ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (#(L.filter fun p => p.1 + p.2 = s) : ℝ) := by
          rw [h, Nat.cast_sum]
      _ ≤ ∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ) * Q⁻¹ := Finset.sum_le_sum htermA
      _ = (∑ s ∈ L.image (fun p : K × K => p.1 + p.2), (R s : ℝ)) * Q⁻¹ := by rw [Finset.sum_mul]
      _ ≤ #A * #B * Q⁻¹ := by gcongr
  have pair27 : ∀ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ InfinitePlaceLogbCond θ A B C p.1 p.2 c) : ℝ) ≤
      (#A) * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
    intro c hc
    have hsub : (A ×ˢ B).filter (fun p => ¬ InfinitePlaceLogbCond θ A B C p.1 p.2 c) ⊆
        (A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T) ∪ Finset.univ.biUnion fun w : InfinitePlace K =>
          (A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
            ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w p.1 p.2 c := by
      intro p hp
      obtain ⟨hUnionEqFinsumMemUnion, hUnivGtGood⟩ := Finset.mem_filter.1 hp
      unfold InfinitePlaceLogbCond at hUnivGtGood
      simp only [not_forall] at hUnivGtGood
      obtain ⟨w, hw⟩ := hUnivGtGood
      rcases le_or_gt (R (p.1 + p.2) : ℝ) T with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hUnionEqFinsumMemUnion, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hUnionEqFinsumMemUnion, h, hw⟩⟩)
    calc (#((A ×ˢ B).filter fun p => ¬ InfinitePlaceLogbCond θ A B C p.1 p.2 c) : ℝ)
        ≤ #((A ×ˢ B).filter (fun p => (R (p.1 + p.2) : ℝ) ≤ T)) + ∑ w : InfinitePlace K,
            (#((A ×ˢ B).filter fun p => T < R (p.1 + p.2) ∧
              ⌊Real.logb 2 (w c)⌋ ∉ imageEmbeddingFilterEmbedding θ A B C w p.1 p.2 c) : ℝ) := by
          have := (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
          exact_mod_cast this
      _ ≤ #A * #B * T⁻¹ + ∑ _w : InfinitePlace K, #A * #B * Q⁻¹ :=
          (add_le_add) finsuppSingle_53 (Finset.sum_le_sum fun w _ => exp151 c hc w)
      _ = #A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcountA := filterEq_55 A B C (fun a b c => ¬ InfinitePlaceLogbCond θ A B C a b c)
  have coeff52 : (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ InfinitePlaceLogbCond θ A B C p.1 p.2 c) : ℝ)) ≤
      (#C) * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum pair27
  have hLogLePow_16 : T⁻¹ ≤ Q⁻¹ := by rw [hT]; exact inv_anti₀ hAevalGtElim (le_mul_of_one_le_right hAevalGtElim.le hQ1Aux)
  have hA' : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hB' : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hC' : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  rw [matrixEqFilter, hcountA, Finset.card_product, Finset.card_product, hPowEqRpowNeg, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_mul, div_le_iff₀ (by positivity)]
  calc _ = (∑ c ∈ C, (#((A ×ˢ B).filter fun p => ¬ InfinitePlaceLogbCond θ A B C p.1 p.2 c) : ℝ)) := by congr!
    _ ≤ #C * (#A * #B * T⁻¹ + Fintype.card (InfinitePlace K) * (#A * #B * Q⁻¹)) := coeff52
    _ = (#A * (#B * #C)) * T⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by ring
    _ ≤ (#A * (#B * #C)) * Q⁻¹ + Fintype.card (InfinitePlace K) * Q⁻¹ * (#A * (#B * #C)) := by gcongr
    _ = (Fintype.card (InfinitePlace K) + 1) * Q⁻¹ * (#A * (#B * #C)) := by ring
end Corollaries.SumProduct.ImageUncurryProdAddMemAddTheory
end
end

/- P.M51028 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical
/-- 沿数域嵌入比较绝对高度及各有限位贡献。 -/ theorem szBd : CharZeroTrdegCond_2 := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, hordAux, hnorm, hsurj, hsum⟩ := CharZeroTrdegCond_2.UnderDefUnderNeBotTheory.valuationEqLeFinrank_3 K' K
  have hdegAux : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have diffExp : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ logNorm p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [affineHeight, hφ, CharZeroTrdegCond_2.InstFintypeElemIdealPrimesOverTheory.heightEqFinrank_3, hdegAux]
    field_simp
  · have h1 : ∑ p ∈ S.image u, logNorm p ≤ ∑ q ∈ S, logNorm q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => diffExp p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [diffExp (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, logNorm p := Finset.sum_nonneg fun p _ => diffExp p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (signedOrder p x) : ℝ) * logNorm p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (diffExp p)
    have htermA : ∀ q ∈ S, (max 0 (signedOrder q (φ x)) : ℝ) * logNorm q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, hordAux, hnorm]
      have hm : max 0 ((e q : ℝ) * signedOrder (u q) x) = e q * max 0 (signedOrder (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have hmainA : ∑ q ∈ S, (max 0 (signedOrder q (φ x)) : ℝ) * logNorm q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl htermA,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hSLeUniv : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl hSLeUniv, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [hdegAux, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (signedOrder q (φ x)) : ℝ) * logNorm q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right hmainA hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, hordAux] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h
end Corollaries.SumProduct
end
end

/- P.M29617 -/
section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain MvPolynomial Arithmetic.V.EffectiveForm
/-- 非零元素的整数阶数为零时，其乘法赋值为一。 -/ private lemma valuationEqOne_161 {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) (h : signedOrder p x = 0) : p.valuation K x = 1 := by
  have h0 : p.valuation K x ≠ 0 := by simpa using hx
  have hl : WithZero.log (p.valuation K x) = 0 := by
    unfold signedOrder at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]
/-- 将二元多项式取作第二坐标减一，把局部项写成正赋值并逐位求和。 -/ theorem boundedDegreeMvPoly_36 : CorollariesCond_311 := by
  intro hB G hF g k hg K _ _ hK s t hs ht hex Q hQ
  have hf : BddDegA g (X 1 - 1 : MvPolynomial (Fin 2) ℤ) := by
    have h1 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.1 1
    have h2 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.2.1 (-1) (by norm_num)
    have h3 := (hB (Fin 2) (Fin 2) 1 g (X 1) (C (-1))).2.2.2.2.2.1 h1 h2
    have h4 := (hB (Fin 2) (Fin 2) 2 g (X 1 + C (-1)) 0).1 (by omega) h3
    simpa [sub_eq_add_neg] using h4
  rcases hF g k (X 1 - 1) hg hf K hK s 1 t (by simp) (by simp) hs one_ne_zero
    (fun j => ⟨(ht j).1, (ht j).2, by simpa using (ht j).2⟩) with h | h
  · exact absurd h hex
  have hQ' : ∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1 := fun p hp =>
    ⟨valuationEqOne_161 p hs (hQ p hp).1,
      fun j => valuationEqOne_161 p (ht j).1 ((hQ p hp).2 j)⟩
  have hE := h Q hQ'
  have hc : ∀ (p : HeightOneSpectrum (𝓞 K)) j,
      Corollaries.LaplacianWNonnegTheory.stepBd2 (p.valuation K) (t j) (1 * t j) = max 0 (signedOrder p (t j - 1)) := by
    intro p j
    simp [Corollaries.LaplacianWNonnegTheory.stepBd2, max_self]
    rfl
  simp only [hc] at hE
  have hH : Corollaries.LaplacianWNonnegTheory.leTransZeroLeOne_2 s 1 t =
      Height.logHeight₁ s + ∑ j, (Height.logHeight₁ (t j) + 2 * Height.logHeight₁ (t j - 1)) := by
    simp only [Corollaries.LaplacianWNonnegTheory.leTransZeroLeOne_2, Height.logHeight₁_one, one_mul, add_zero]
    congr 1; refine sum_congr rfl fun j _ => by ring
  rw [hH] at hE
  have hstepA : ∀ p ∈ Q, ∑ j, (max 0 (signedOrder p (t j - 1)) : ℝ) * logNorm p ≤
      ((∑ j, max 0 (signedOrder p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (signedOrder p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries.LaplacianWNonnegTheory.logNorm p + logNorm p := by
    intro p _
    have hn : (0 : ℝ) ≤ logNorm p := Real.log_natCast_nonneg _
    have hi : ((if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (signedOrder p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
    have : Corollaries.LaplacianWNonnegTheory.logNorm p = logNorm p := rfl
    rw [this, ← sum_mul]; push_cast at hi ⊢; nlinarith
  calc ∑ p ∈ Q, ∑ j, (max 0 (signedOrder p (t j - 1)) : ℝ) * logNorm p
      ≤ ∑ p ∈ Q, (((∑ j, max 0 (signedOrder p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (signedOrder p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries.LaplacianWNonnegTheory.logNorm p + logNorm p) :=
        sum_le_sum hstepA
    _ ≤ _ := by rw [sum_add_distrib]; linarith
end Corollaries.SumProduct
end

end
