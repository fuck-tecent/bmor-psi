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

/-! 从和集与积集的基数界提取局部赋值信息。以生成元的高度控制判别式的对数。逐级比较和集与积集的增长，推出多重和积界。 -/

/- P.M46626 -/
section
noncomputable section
namespace Corollaries.SumProduct.MaxSubMinEqAbsLeMapSumTheory
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory LeMapSumFilterFilterTheory
open scoped Classical
variable {Ω γ : Type}
/-- 证明两组条件等价。 -/ theorem addIff_17 (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith
/-- 以 |a - b| 作为左端的上界。 -/ theorem rangeBound_73 (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := addIff_17 j a
      have e2 := addIff_17 j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega
/-- 证明 (ν.fiberPairLaw W).w p 非负。 -/ theorem valueNonneg_72 (ν : FiniteLaw Ω) (hν : ν.IsProbability) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.fiberPairLaw W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)
/-- 估计 κ 的上界。 -/ theorem mulBoundAux_216 (ν : FiniteLaw Ω) (hν : ν.IsProbability) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (hOneBd3 : 2 * κ ≤ 1) (hc : logAux_22 (2 * κ) ≤ c)
    (hCStrictBd2 : ∀ j < r, c < ν.condEntropy (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set isRelBind := ν.fiberPairLaw W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => isRelBind.massOf (E j) with circleMapAux_6
  have hw : ∀ p, 0 ≤ isRelBind.w p := valueNonneg_72 ν hν W
  have hq : ∀ j ∈ Finset.range r, c < logAux_22 (q j) := fun j hj =>
    (hCStrictBd2 j (Finset.mem_range.mp hj)).trans_le (logBound_280 ν hν _ W)
  have hq0Aux : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have hCompletionEqEqUnfold : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * isRelBind.massOf (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ isRelBind.supp, isRelBind.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [circleMapAux_6, FiniteLaw.massOf, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases he : E j p <;> simp only [he, if_true, if_false]
    have coeff52 : ∑ p ∈ isRelBind.supp, isRelBind.w p = 1 := by
      have := oneEq_157 ν hν W
      simpa [FiniteLaw.massOf] using this
    have h2 : ∀ p ∈ isRelBind.supp, isRelBind.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then isRelBind.w p else 0) + κ * r * isRelBind.w p := by
      intro p _
      have hN := rangeBound_73 (D p.1) (D p.2) r
      have hLogBound : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have hNBound_6 := mul_le_mul_of_nonneg_left hLogBound (hw p)
      have hMulLeMulOfNonnegLeftEq_10 : 0 ≤ κ * r * isRelBind.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have hAddEqCeilLtAddOne_7 : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ isRelBind.supp, isRelBind.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ isRelBind.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then isRelBind.w p else 0) + κ * r * isRelBind.w p) :=
          Finset.sum_le_sum h2
      _ = r * isRelBind.massOf (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, coeff52, ← Finset.sum_filter]
          simp [FiniteLaw.massOf]
  have hRangeEq_55 : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hJA := concaveOnIci.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) hRangeEq_55 (fun j _ => Set.mem_Ici.mpr (hq0Aux j))
  simp only [smul_eq_mul] at hJA
  have hlowAux : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * logAux_22 (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * logAux_22 (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, hRangeEq_55, one_mul] at this
  have spanUniv_33 : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * isRelBind.massOf (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * isRelBind.massOf (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        isRelBind.massOf (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hq0Aux j)
  have := logBound_95 hm0 spanUniv_33 hOneBd3
  linarith
section UFRep
variable {Ω₁ Ω₂ α β : Type}
/-- 证明 ν.massOf E ≤ ν.massOf F。 -/ theorem unfoldMatrixLe {Ω' : Type} (ν : FiniteLaw Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.massOf E ≤ ν.massOf F := by
  unfold FiniteLaw.massOf
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩
/-- 证明 ν.massOf G ≤ ν.massOf E + ν.massOf F。 -/ theorem addBound_91 {Ω' : Type} (ν : FiniteLaw Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.massOf G ≤ ν.massOf E + ν.massOf F := by
  unfold FiniteLaw.massOf
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]
/-- 证明 logAux_22 (t ^ 2) ≤ 3 * t。 -/ theorem logLeMul_22 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : logAux_22 (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [logAux_22]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have hl2Aux : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [logAux_22, hl2Aux]
  nlinarith
/-- 估计事件权重的上界。 -/ theorem lamBound_49 (μ : FiniteLaw Ω₁) (hμ : μ.IsProbability) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (hLamEq_15 : ∀ l, 2 * μ.massOf (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.massOf (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine mulBoundAux_201 μ hμ _ lam fun l => le_trans ?_ (hLamEq_15 l)
  have := unfoldMatrixLe μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith
/-- 选取 κ₁ 使 0 < κ₁。 -/ theorem evalIff (ε θ : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : 0 < θ) (hIsNonarchimedeanBound : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), LamCond_10 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < arithmeticOrder_4 μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have ht0Aux : 0 < t := by positivity
  have ht1Aux : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hToNNRealEqNNReal
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.productLaw μ₂ with logFinrankOrder
  have hν : ν.IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with submodAux_696
  have hOneBd3 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hPowBound_83 : logAux_22 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := logLeMul_22 ht0Aux.le ht1Aux
    rw [submodAux_696]; rw [ht] at this; linarith
  have hrrAux : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.fiberPairLaw W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [FiniteLaw.fiberPairLaw, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have algebraMapAux_149 := valueNonneg_72 ν hν W
  have hCardEqMinIndexCard : μ₁.massOf (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₁ h₁.1 fun ω _ h => ?_
    rw [hrrAux] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hArithOrderBound : μ₂.massOf (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine addBound_91 μ₂ h₂.1 fun ω _ h => ?_
    rw [hrrAux] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : FiniteLaw Ω') (hμ : μ.IsProbability) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.massOf (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl < ν.condEntropy (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.massOf (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hLamEq_15 hnc hbig
    refine mulBoundAux_216 ν hν W D r hr (t ^ 2 / 2) c (by positivity) hOneBd3 hPowBound_83 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hJNeR : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := lamBound_49 μ hμ Z cl hLamEq_15 _ hρ
    have hmono := unfoldMatrixLe μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hJNeR h)
    have hH : θ / 8 < μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [submodAux_696]; nlinarith
      linarith
  have hSupp : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.fiberPairLaw W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (unfoldMatrixLe _ algebraMapAux_149 fun p hp hle => (hD p hp) ▸ hle)
  have hSupp_3 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.fiberPairLaw W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSupp_2 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.fiberPairLaw W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hSEq_3 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.massOf (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.massOf fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hSEq_4 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.massOf (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.massOf fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have cardBaseChange : θ / 4 < μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold arithmeticOrder_4 at hToNNRealEqNNReal
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases cardBaseChange with h | h | h | h
  · exact hSupp (fun ω => 1 * X ω.1) (hSupp_3 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hSEq_3 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * X ω.1) (hSupp_3 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hSEq_3 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hSupp (fun ω => 1 * Y ω.2) (hSupp_2 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hSEq_4 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * Y ω.2) (hSupp_2 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hSEq_4 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)
end UFRep
end Corollaries.SumProduct.MaxSubMinEqAbsLeMapSumTheory
end
end

/- P.M91124 -/
section
noncomputable section
namespace Corollaries.SumProduct.LogNonposSuppTheory
open Finset Real SuppLamTheory
open scoped Classical
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 选取 θ 使 0 < θ。 -/ theorem rangeBound_38 (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.massOf (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.massOf (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
        logAux_22 (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) +
        μ.massOf (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, hLe_81, hW⟩ := NegMulLogZeroDivSqrtTheory.logPos6 ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetAux r R hR hrR hneg logNonpos_4 η hη
  have hw' := hμ.1
  have sqrtCard_3 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have hcvImpl : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := MaxSubMinEqAbsLeMapSumTheory.addIff_17 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.massOf (fun ω => (R : ℤ) < V ω) with algebraMapAux_188
  have hw0 : 0 ≤ w := valueNonneg_44 μ hμ _
  have hAlgebraMapEq_13 : w ≤ θ := (MaxSubMinEqAbsLeMapSumTheory.unfoldMatrixLe μ hw' fun ω _ h => by omega).trans logNonpos_4
  have hM : ∀ l, 0 ≤ μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l) ∧
      μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (valueNonneg_44 μ hμ _) (valueNonneg_44 μ hμ _), div_le_one_of_le₀ ?_ (valueNonneg_44 μ hμ _)⟩
    exact unfoldMatrixLe_2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (logAux_22 (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hAlgebraMapEq_13 hη
  choose t q ht0Aux ht1Aux hq0Aux hq1Aux hbound using hex
  have step : ∀ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => SumPropEqIffIffTheory.suppBound_3 bGt μ Z V c W hμ hdetAux _ t q ht0Aux ht1Aux hq0Aux hq1Aux
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppEq μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have mapsToE : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.massOf fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.massOf (fun ω => c ω = l) with hm
    set A := μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with toFinsetAux_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := valueNonneg_44 μ hμ _
    have hA0Aux : 0 ≤ A := valueNonneg_44 μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) hA0Aux
      · rw [lmulCharpoly_5]; field_simp
    have k1A : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (ht0Aux l).le (ht1Aux l).le]
    have k2A : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [ht1Aux l] : 0 ≤ 1 - t l) (by linarith [ht0Aux l])]
    have k3 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (hq0Aux l).le (hq1Aux l).le]
    have k4 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [hq1Aux l] : 0 ≤ 1 - q l) (by linarith [hq0Aux l])]
    have Sc : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => unfoldMatrixLe_2 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (hcvImpl _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE2Aux : (μ.massOf fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg hA0Aux
    have hMap_7 : (μ.massOf fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left logNonpos_4 hA0Aux
    have fullCond : (μ.massOf fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have hLogNonpos := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCond.filterLeMul R r (2 * R) (Z ω)))
    have hCountEq_2 := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCond.filterLeMul R r (2 * R) (Z ω + r)))
    have genSubgroupEquiv : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.massOf fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.massOf (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => by
          have h1 := (hcvImpl _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((hcvImpl _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Aux
      have h6Aux := mul_le_mul_of_nonneg_left hE2Aux (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have CoeffZero : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.massOf fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.massOf (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.massOf (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((hcvImpl _ _).mpr h')
        have h2 := (hcvImpl _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, fullCond]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Aux
      have h6Aux := mul_le_mul_of_nonneg_left hMap_7 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← toFinsetAux_2, ← hm, ← lmulCharpoly_5] at hb
    have f1 := mul_le_mul_of_nonneg_right genSubgroupEquiv k1A
    have f3A := mul_le_mul_of_nonneg_right Sc k3
    have f4 := mul_le_mul_of_nonneg_right CoeffZero k4
    rw [hA] at f1 f3A f4
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (logAux_22 P + w) + η)) =
        R * m * (3 * ε / 256 * (logAux_22 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum mapsToE
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring
end Corollaries.SumProduct.LogNonposSuppTheory
end
end

/- P.M64160 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Height AbcStatement
open scoped Pointwise Classical
/-- 将同一纤维上不同取值的概率阈值取为 2^(-50s)。 -/ def EntropyDecay : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → EntropyContraction ε (1 / 2 ^ (50 * s))
/-- 以整数变量的条件中位数为零为前提，要求同纤维内存在足够多的分离点对，或两变量几乎处处为零。 -/ def ConditionalSpread (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsProbability → μ₂.IsProbability →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.massOf (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.massOf fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.massOf (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.massOf fun ω => mu ω = l) →
  (μ₁.productLaw μ₂).Determines W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.productLaw μ₂).massOf (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.meanOf (fun ω => |(X ω : ℝ)|) + μ₂.meanOf (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ
/-- 指定整数变量分离估计所用的一对互为倒数的常数。 -/ def UniformSpread : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  ConditionalSpread ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))
/-- 和集偏小时，要求已知乘积后右因子的无穷位分类熵至多为 η log N 的七十分之一。 -/ def QuotientEntropyBound : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk (dyadicClasses K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N
/-- 在每个相关素位要求存在整数中心和正尺度 Δ，以控制偏差并保证纤维内的分离。 -/ def ValuationSpread : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → ConditionalSpread ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.TerminalState P A B C ε κ R₀ →
    ∀ q ∈ σ.varyingPlaces P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.SeparatedAt B C q Δ m K₁ κ₁
/-- 由赋值偏差估计和熵收缩条件导出大纤维中局部邻近的概率下界。 -/ def ValuationConcentration : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → EntropyContraction ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.TerminalState P A B C ε κ R₀ → ∀ q ∈ σ.varyingPlaces P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.SeparatedAt B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.closePairMass B C q Δ R₀
/-- 若和集与积集都偏小，则要求存在带权的集合族，在各个指定素位都有大量邻近点对。 -/ def ClusterFromSmallImages : Prop := ∀ n u R₀ : ℕ, tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → WeightedCluster K (1 / u) u R₀
/-- 把两个熵估计、无穷位分类及两个有限位估计合并为聚集条件。 -/ def ClusterExtraction : Prop := EntropyDecay → UniformSpread → QuotientEntropyBound → ValuationSpread → ValuationConcentration → ClusterFromSmallImages
/-- 以域次数与高度上界控制数域中不同元素的总数。 -/ def BoundedHeightCount : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))
/-- 限制直积中满足小系数低次非零多项式关系的点所占的比例。 -/ def ExceptionalCount : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => Exceptional e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)
/-- 以数域生成元的共同高度上界估计对数判别式。 -/ def GeneratedFieldDiscriminant : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)
/-- 在例外集之外，以素位权重与各坐标的高度控制减一后的正赋值和。 -/ def NormalizedUnitProximity (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
    ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm q + (4 * r ^ 2 + 1) * T + ε * ∑ j, affineHeight (u j) + (2 * r ^ 2 + 2 * k + G g)
/-- 由判别式估计将原高度不等式化为适于聚集问题的形式。 -/ def NormalizeDiscriminant : Prop := GeneratedFieldDiscriminant → ∀ G : ℕ → ℕ, UnitProximityBound G → NormalizedUnitProximity G
/-- 在给定次数和显式基数门槛下排除带权的局部聚集。 -/ def NoLargeCluster (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ WeightedCluster K (1 / u) u (2 ^ (G g + 2) ^ g)
/-- 由有界高度计数、例外点计数与赋值和估计推出排除结论。 -/ def ClusterExclusion : Prop := BoundedHeightCount → ExceptionalCount → ∀ G, NormalizedUnitProximity G → NoLargeCluster G
/-- 从三集合门槛推出任意重数 h 的系数，精度分母放大 h 的平方倍。 -/ def ManyFoldTransfer : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → SumProductWith N₀ →
  ManyFoldWith fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h
/-- 记录幂塔的单调性、初值下界及两个九层塔比较式。 -/ def TowerComparisons : Prop := (∀ j x y, x ≤ y → tower j x ≤ tower j y) ∧ (∀ j x, x ≤ tower j x) ∧
  (∀ d n u g : ℕ, u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * tower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)
/-- 反设和积都偏小。三层塔控制熵参数，五层塔给出高度界，九层塔允许在同一尺度上提取并排除聚集。再由逐级增长推出多重结论。 -/ theorem combineEstimates (left : ClusterFromSmallImages) (primeDefectAxioms : TowerComparisons) (telescope : ManyFoldTransfer)
    (none : NoLargeCluster fun g => tower 5 (10 ^ 8 * (g + 1) ^ 3)) : ThreeSets ∧ ManyTerms := by
  obtain ⟨mono, self, three, many⟩ := primeDefectAxioms
  have sp : ThreeSets := by
    intro d n F _ _ hF A B C N hA hB hC dirAux_15 muAux hAN hBN hCNImpl hN
    by_contra h
    push Not at h
    -- 把域次数上界 d 加到三层塔的初值，使 u 同时支配域次数和熵参数。
    obtain ⟨u, hu⟩ : ∃ u, u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ tower 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    -- 将九层门槛代入提取引理。两条非严格上界给出的集合族恰被高度界排除。
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC dirAux_15 muAux
        hAN hBN hCNImpl ((three d n u g hu hg).trans hN) h.1 h.2)
  -- 用三集合界控制逐级增长，再把所得系数放宽到指定的九层塔。
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M44750 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Real SuppLamTheory NegMulLogZeroDivSqrtTheory
/-- 要求存在 t 等，使所列约束同时成立。 -/ def LogCond_12 (ε θ : ℝ) : Prop :=
  ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
    2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logAux_22 P + w) + δ
/-- 证明条件 LogCond_12 ε θ'。 -/ theorem LogCond_12.mono {ε θ θ' : ℝ} (h : LogCond_12 ε θ) (hIcoMem : θ' ≤ θ) : LogCond_12 ε θ' := by
  intro P w δ hP hP1 hw hAlgebraMapEq_13 hδ
  obtain ⟨t, q, ht0Aux, ht1Aux, hq0Aux, hq1Aux, hb⟩ := h P w δ hP hP1 hw (hAlgebraMapEq_13.trans hIcoMem) hδ
  refine ⟨t, q, ht0Aux, ht1Aux, hq0Aux, hq1Aux, le_trans ?_ hb⟩
  have h1 : 0 ≤ -Real.log t := by have := Real.log_nonpos ht0Aux.le ht1Aux.le; linarith
  have h2 : 0 ≤ -Real.log (1 - q) := by have := Real.log_nonpos (by linarith) (by linarith : 1 - q ≤ 1); linarith
  have h3 : 2 * θ' * P * -Real.log t ≤ 2 * θ * P * -Real.log t := by gcongr
  have h4 : (2 * θ' * P + w) * -Real.log (1 - q) ≤ (2 * θ * P + w) * -Real.log (1 - q) := by gcongr
  linarith
/-- 证明 -Real.log (1 - x) ≤ 2 * x。 -/ private lemma logBound_72 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hvAux : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith
/-- 证明 x * -Real.log x ≤ 2 * Real.sqrt x。 -/ private lemma logLeSqrt_6 {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith
/-- 选取 t 使 0 < t。 -/ private lemma logPos_33 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * logAux_22 P + δ := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := logBound_72 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := logBound_72 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := logLeSqrt_6 (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have h6Aux : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hAevalEq_13
    have h8Aux : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right h8Aux hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith
/-- 选取 q 使 0 < q。 -/ private lemma logPos_34 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hs2Aux : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  refine ⟨om, pEqZero_2, by linarith, ?_⟩
  have h1 := logBound_72 pEqZero_2.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (hs2Aux.trans' h3.le) pEqZero_2.le
          rwa [← mul_assoc, mul_one_div_cancel pEqZero_2.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have h6Aux : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h8Aux := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have e3A : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have e4 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h9Aux : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, e4]
  linarith
/-- 选取 q 使 0 < q。 -/ private lemma logPos_28 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s)
    (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hAlgebraMapEq_13 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have hValueNeZero_17 : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have hAlgOfSizeGt : ξ ≤ 3 * s := by rw [hξ]; linarith
  have hValueEqZero_25 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div hValueNeZero_17.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have l2A := logLeSqrt_6 hValueNeZero_17
  have expLeNorm : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have logAux_152 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log hValueNeZero_17 (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have k1A : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) logAux_152 (by positivity)
  have k2A : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left l2A hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have k3 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have k4 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hP
  have k6 : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have frameA6 : 0 ≤ om * w := by positivity
  have frame7 : 0 ≤ om * (P * -Real.log P) := by positivity
  have frameAux_21 : 0 ≤ P * om := by positivity
  have e5 : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, e5]
  linarith
/-- 证明所列各项对数条件。 -/ theorem minPosAux (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    0 < (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ∧
      (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 ≤ 1 / 4 ∧
      LogCond_12 ε ((min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2) := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  rw [← hom]
  have pEqZero_2 : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have hs2Aux : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have hSBound_16 : s ≤ om / 16384 := by nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw hAlgebraMapEq_13 hδ
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, ht0Aux, ht1Aux, htbAux⟩ := logPos_33 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hδ
  obtain ⟨q, hq0Aux, hq1Aux, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact logPos_34 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hs2Aux hPs
    · exact logPos_28 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hAlgebraMapEq_13 hPs
  refine ⟨t, q, ht0Aux, ht1Aux, hq0Aux, hq1Aux, ?_⟩
  have hConstEqZero : 0 ≤ logAux_22 P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h9Aux : 0 ≤ om * logAux_22 P := by positivity
  have h10Aux : 0 ≤ om * w := by positivity
  linarith
/-- 估计 1 / 2 ^ (5000 * s ^ 2) 的上界。 -/ theorem powLeMin_5 (s : ℕ) (ε : ℝ) (hSubMemPow : ε ≤ 1) (hPowStrictBound_2 : 1 ≤ ε * s) :
    1 / 2 ^ (5000 * s ^ 2) ≤ (min ((ε / 256) ^ 2 / 64) (Real.exp ((1 / (ε / 256)) * Real.log (ε / 256)))) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hExp : 1 ≤ s := by exact_mod_cast hs1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2500 * s ^ 2 := ⟨_, rfl⟩
  have hN' : (N : ℝ) = 2500 * (s : ℝ) ^ 2 := by rw [hN]; push_cast; ring
  have hsq : (1 : ℝ) / 2 ^ (5000 * s ^ 2) = (1 / 2 ^ N) ^ 2 := by
    rw [hN, div_pow, one_pow, ← pow_mul]; ring_nf
  rw [hsq]
  apply pow_le_pow_left₀ (by positivity)
  apply le_min
  · have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) ≤ (ε / 256) ^ 2 / 64 := by
      have e : (1 : ℝ) / (2 ^ 22 * (s : ℝ) ^ 2) = (1 / (s : ℝ) / 256) ^ 2 / 64 := by
        field_simp; norm_num
      rw [e]
      gcongr
    have h2n : 2 ^ 22 * s ^ 2 ≤ 2 ^ N := by
      have hs2Aux : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hExp
      have hle : 22 + s ^ 2 ≤ N := by rw [hN]; linarith
      calc 2 ^ 22 * s ^ 2 ≤ 2 ^ 22 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (22 + s ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : (2 : ℝ) ^ 22 * (s : ℝ) ^ 2 ≤ 2 ^ N := by exact_mod_cast h2n
    calc (1 : ℝ) / 2 ^ N ≤ 1 / (2 ^ 22 * (s : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h2
      _ ≤ _ := h1
  · have pEqZero_2 : 0 < ε / 256 := by positivity
    have hL : Real.log (ε / 256) ≤    0 := Real.log_nonpos pEqZero_2.le (by linarith)
    have hinv : 1 / (ε / 256) ≤ 256   * s := by
      rw [div_le_iff₀ pEqZero_2]; nlinarith
    have hprodA : Real.log (ε / 256) + Real.log (256 * s) = Real.log (ε * s) := by
      rw [← Real.log_mul pEqZero_2.ne' (by positivity)]; congr 1; ring
    have hpos : 0 ≤ Real.log (ε * s)  := Real.log_nonneg hPowStrictBound_2
    have hPowEqBy_168 : 256 * s ≤ 2 ^ (9 * s) := by
      calc 256 * s ≤ 2 ^ 8 * 2 ^ s    := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (8 + s) := (pow_add   _ _ _).symm
        _ ≤ 2 ^ (9 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h9Aux : (256 : ℝ) * s ≤ 2 ^ (9 * s) := by exact_mod_cast hPowEqBy_168
    have diffExp : Real.log (256 * s) ≤ 9 * s * Real.log 2 := by
      calc Real.log (256 * s) ≤ Real.log (2 ^ (9 * s)) := Real.log_le_log (by positivity) h9Aux
        _ = 9 * s * Real.log 2 := by  rw [Real.log_pow]; push_cast; ring
    have hl2Aux : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hA : 256 * (s : ℝ) * Real.log (ε / 256) ≤ (1 / (ε / 256)) * Real.log (ε / 256) :=
      mul_le_mul_of_nonpos_right hinv hL
    have hB : 256 * (s : ℝ) * (-(9    * s * Real.log 2)) ≤ 256 * (s : ℝ) * Real.log (ε / 256) :=
      mul_le_mul_of_nonneg_left (by   linarith) (by positivity)
    have hC : 0 ≤ (s : ℝ) ^ 2 * Real.log 2 := by positivity
    have hexpAux : (1 : ℝ) / 2 ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [hexpAux, Real.exp_le_exp, hN']
    nlinarith
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M30902 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real SuppLamTheory
open scoped Classical
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 估计有限和的上界。 -/ theorem rangeBound_60 (bGt : EntropyRules) (ε : ℝ) (θ : ℝ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) :
    ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.massOf (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.massOf (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
        logAux_22 (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) +
        μ.massOf (fun ω => (R : ℤ) < V ω)) + η) := by
  intro Ω δ γ μ Z V c W hμ hind hdetAux r R hR hrR hneg logNonpos_4 η hη
  have hw' := hμ.1
  have sqrtCard_3 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have hcvImpl : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := MaxSubMinEqAbsLeMapSumTheory.addIff_17 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.massOf (fun ω => (R : ℤ) < V ω) with algebraMapAux_188
  have hw0 : 0 ≤ w := valueNonneg_44 μ hμ _
  have hAlgebraMapEq_13 : w ≤ θ := (MaxSubMinEqAbsLeMapSumTheory.unfoldMatrixLe μ hw' fun ω _ h => by omega).trans logNonpos_4
  have hM : ∀ l, 0 ≤ μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l) ∧
      μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (valueNonneg_44 μ hμ _) (valueNonneg_44 μ hμ _), div_le_one_of_le₀ ?_ (valueNonneg_44 μ hμ _)⟩
    exact unfoldMatrixLe_2 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (logAux_22 (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hAlgebraMapEq_13 hη
  choose t q ht0Aux ht1Aux hq0Aux hq1Aux hbound using hex
  have step : ∀ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => SumPropEqIffIffTheory.suppBound_3 bGt μ Z V c W hμ hdetAux _ t q ht0Aux ht1Aux hq0Aux hq1Aux
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppEq μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have mapsToE : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.massOf fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.massOf (fun ω => c ω = l) with hm
    set A := μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with toFinsetAux_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := valueNonneg_44 μ hμ _
    have hA0Aux : 0 ≤ A := valueNonneg_44 μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := unfoldMatrixLe_2 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) hA0Aux
      · rw [lmulCharpoly_5]; field_simp
    have k1A : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (ht0Aux l).le (ht1Aux l).le]
    have k2A : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [ht1Aux l] : 0 ≤ 1 - t l) (by linarith [ht0Aux l])]
    have k3 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (hq0Aux l).le (hq1Aux l).le]
    have k4 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [hq1Aux l] : 0 ≤ 1 - q l) (by linarith [hq0Aux l])]
    have Sc : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => unfoldMatrixLe_2 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (hcvImpl _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE2Aux : (μ.massOf fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg hA0Aux
    have hMap_7 : (μ.massOf fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left logNonpos_4 hA0Aux
    have fullCond : (μ.massOf fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have hLogNonpos := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCond.filterLeMul R r (2 * R) (Z ω)))
    have hCountEq_2 := IfFalseSumFilterTheory.rangeLeMul_3 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (IccCardCond.filterLeMul R r (2 * R) (Z ω + r)))
    have genSubgroupEquiv : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.massOf fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.massOf (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => by
          have h1 := (hcvImpl _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((hcvImpl _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Aux
      have h6Aux := mul_le_mul_of_nonneg_left hE2Aux (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have CoeffZero : ∑ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.massOf fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.massOf fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.massOf (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.massOf (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((hcvImpl _ _).mpr h')
        have h2 := (hcvImpl _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, fullCond]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR hA0Aux
      have h6Aux := mul_le_mul_of_nonneg_left hMap_7 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← toFinsetAux_2, ← hm, ← lmulCharpoly_5] at hb
    have f1 := mul_le_mul_of_nonneg_right genSubgroupEquiv k1A
    have f3A := mul_le_mul_of_nonneg_right Sc k3
    have f4 := mul_le_mul_of_nonneg_right CoeffZero k4
    rw [hA] at f1 f3A f4
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (logAux_22 P + w) + η)) =
        R * m * (3 * ε / 256 * (logAux_22 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum mapsToE
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M29652 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real SuppLamTheory
open scoped Classical
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma massOfMonoSubset {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E 非负。 -/ private lemma massOfNonnegEvent {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 估计条件熵的上界。 -/ theorem suppPos_2 (bGt : EntropyRules) (ε : ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) :
    ∀ {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsProbability →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.massOf (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.massOf (fun ω => A (c ω) (Z ω)) * μ.massOf (fun ω => B (V ω))) →
    μ.Determines W (fun ω => (c ω, Z ω + V ω)) →
    μ.massOf (fun ω => V ω < 0) ≤ θ → μ.massOf (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
        logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) +
        μ.massOf (fun ω => 0 < V ω)) + η := by
  intro Ω δ γ μ Z V c W hμ hind hdetAux hneg hpos η hη
  set w := μ.massOf (fun ω => 0 < V ω) with algebraMapAux_188
  have hw0 : 0 ≤ w := massOfNonnegEvent μ hμ _
  have hM : ∀ l, 0 ≤ μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l) ∧
      μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (massOfNonnegEvent μ hμ _) (massOfNonnegEvent μ hμ _), div_le_one_of_le₀ ?_ (massOfNonnegEvent μ hμ _)⟩
    exact massOfMonoSubset μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q ht0Aux ht1Aux hq0Aux hq1Aux hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, ht0Aux, ht1Aux, hq0Aux, hq1Aux]
  have hdet' : μ.Determines W Y := by
    intro ω hω ω' hSc4 h
    have := hdetAux ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have step1A : μ.condEntropy x W ≤ μ.condEntropy x Y := (bGt μ x Y W hμ).2.2.2.1 hdet'
  have step2Impl := FilterFilterSumFiberwiseOfMapsToTheory.suppBound μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (massOfNonnegEvent μ hμ _) (hnl y).1) (mul_nonneg (massOfNonnegEvent μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  have hExpBd9 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have hLogBound_61 : ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) = 1 := by
    have := ConcaveOnIdConcaveOnTheory.suppEq μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have mapsToE : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.massOf fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.massOf (fun ω => c ω = l) with hm
    set A := μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) with toFinsetAux_2
    set P := A / m with lmulCharpoly_5
    have hm0 : 0 ≤ m := massOfNonnegEvent μ hμ _
    have isCoprimeAlgebraMap_2 : A ≤ m := massOfMonoSubset μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ isCoprimeAlgebraMap_2) (massOfNonnegEvent μ hμ _)
      · rw [lmulCharpoly_5]; field_simp
    have hLogLePow_11 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [hLogLePow_11, hQF]
    have e1 : (μ.massOf fun ω => x ω ∧ Y ω = (True, l)) ≤ A := massOfMonoSubset μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (hExpBd9 _).mp h.1⟩
    have e2 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [algebraMapAux_188, ← this]
      refine massOfMonoSubset μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (hExpBd9 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((hExpBd9 _).mpr h')
      omega
    have e3A : (μ.massOf fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.massOf (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := massOfMonoSubset μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (hExpBd9 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((hExpBd9 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.massOf (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (massOfNonnegEvent μ hμ _)
    have e4 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := massOfMonoSubset μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have n2A := hnl (False, l)
    rw [hLogLePow_11] at n1
    rw [hQF] at n2A
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have f3A := mul_le_mul_of_nonneg_right e3A n2A.1
    have f4 := mul_le_mul_of_nonneg_right e4 n2A.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← toFinsetAux_2, ← hm, ← lmulCharpoly_5] at hb
    have hP0 : 0 ≤ P := div_nonneg (massOfNonnegEvent μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := n2A.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 f3A
    nlinarith
  calc μ.condEntropy x W ≤ _ := step1A.trans step2Impl
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) * (3 * ε / 256 * (logAux_22
        (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum mapsToE
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hLogBound_61, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M02774 -/
section
open NumberField Module Height
namespace Corollaries.SumProduct.ExplicitConstantsForm
/-- 按构造子分别给出 idealAux_16 的值。 -/ private def idealAux_16 {K : Type*} [Mul K] [One K] {k : ℕ} (v : Fin k → K) : ℕ → Set K
  | 0 => {1}
  | n + 1 => idealAux_16 v n ∪ ⋃ i, (fun x => v i * x) '' idealAux_16 v n
variable {K : Type*} [Field K] [NumberField K]
/-- 证明 ‖σ x‖ ≤ mulHeight₁ x。 -/ private lemma normLeHeight_2 (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  set w := InfinitePlace.mk σ
  have h1 : ∀ v : InfinitePlace K, 1 ≤ max (v x) 1 ^ v.mult := fun v => one_le_pow₀ (le_max_right _ _)
  have hw : ‖σ x‖ ≤ max (w x) 1 ^ w.mult := by
    rw [← InfinitePlace.apply σ x]
    exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) w.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq]
  calc ‖σ x‖ ≤ max (w x) 1 ^ w.mult := hw
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
        exact le_mul_of_one_le_right (zero_le_one.trans (h1 w)) (Finset.one_le_prod₀ fun v _ => h1 v)
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun v _ => h1 v))
        (one_le_finprod fun v => le_max_right _ _)
/-- 证明 |(discr K : ℚ)| ≤ |Algebra.discr ℚ b|。 -/ private lemma discrBound_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) : |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e' := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hP : ∀ i j, IsIntegral ℤ (e'.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply]
    obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hb j)
    rw [← hx, Basis.repr_reindex, Finsupp.equivMapDomain_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hP i j)
  have key : Algebra.discr ℚ b = (z : ℚ) ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← e'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, ← hz, coe_discr]
    simp [e', Basis.coe_reindex, Algebra.discr_reindex]
  have hz0Aux : z ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using key)
  have hz1Aux : (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have := sq_pos_of_ne_zero hz0Aux
      omega
    exact_mod_cast this
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (z : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hz1Aux
/-- 估计 |(discr K : ℝ)| 的上界。 -/ private lemma discrFinrank_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) {M : ℝ} (hM : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ M) :
    |(discr K : ℝ)| ≤ ((finrank ℚ K).factorial * M ^ finrank ℚ K) ^ 2 := by
  classical
  have hcard : Fintype.card ι = finrank ℚ K := (finrank_eq_card_basis b).symm
  let eq : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hcard])
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (⇑b) eq
  have hdetAux : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ≤
      (finrank ℚ K).factorial * M ^ finrank ℚ K := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq) (x := M) ?_
    · simpa [hcard] using this
    · intro i j
      simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hM i (eq j).toRingHom
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ^ 2 := by
    rw [← norm_pow, ← h]
    simp
  have h1 := discrBound_4 b hb
  calc |(discr K : ℝ)| = ((|(discr K : ℚ)| : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ |(Algebra.discr ℚ b : ℝ)| := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hdetAux 2
omit [NumberField K] in
/-- 归纳得 idealAux_16 v m ⊆ idealAux_16 v n。 -/ private lemma idealInclusion_6 {k : ℕ} (v : Fin k → K) {m n : ℕ} (h : m ≤ n) :
    idealAux_16 v m ⊆ idealAux_16 v n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left
omit [NumberField K] in
/-- 归纳得 x 在整数环上整。 -/ private lemma isIntegralAux_139 {k : ℕ} {v : Fin k → K} (hvAux : ∀ i, IsIntegral ℤ (v i))
    {n : ℕ} {x : K} (hx : x ∈ idealAux_16 v n) : IsIntegral ℤ x := by
  induction n generalizing x with
  | zero =>
    rw [idealAux_16, Set.mem_singleton_iff] at hx
    exact hx ▸ isIntegral_one
  | succ n ih =>
    rcases hx with hx | hx
    · exact ih hx
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      exact (hvAux i).mul (ih hy)
omit [NumberField K] in
/-- 归纳得 ‖σ x‖ ≤ R ^ n。 -/ private lemma normLePow_28 {k : ℕ} {v : Fin k → K} {R : ℝ} (hR : 1 ≤ R) (σ : K →+* ℂ)
    (hvAux : ∀ i, ‖σ (v i)‖ ≤ R) {n : ℕ} {x : K} (hx : x ∈ idealAux_16 v n) : ‖σ x‖ ≤ R ^ n := by
  induction n generalizing x with
  | zero =>
    rw [idealAux_16, Set.mem_singleton_iff] at hx
    simp [hx]
  | succ n ih =>
    rcases hx with hx | hx
    · exact (ih hx).trans (pow_le_pow_right₀ hR n.le_succ)
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      rw [map_mul, norm_mul, pow_succ']
      exact mul_le_mul (hvAux i) (ih hy) (norm_nonneg _) (zero_le_one.trans hR)
/-- 证明 v i * x 属于右端集合。 -/ private lemma mulMemSubmod_39 {k : ℕ} (v : Fin k → K) (i : Fin k) {n : ℕ} {x : K}
    (hx : x ∈ Submodule.span ℚ (idealAux_16 v n)) :
    v i * x ∈ Submodule.span ℚ (idealAux_16 v (n + 1)) := by
  have hle : Submodule.map (LinearMap.mulLeft ℚ (v i)) (Submodule.span ℚ (idealAux_16 v n)) ≤
      Submodule.span ℚ (idealAux_16 v (n + 1)) := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  exact hle (Submodule.mem_map_of_mem hx)
/-- 证明 Submodule.span ℚ (idealAux_16 v n) = ⊤。 -/ private lemma submodEqTop_37 {k : ℕ} {v : Fin k → K}
    (hvAux : Algebra.adjoin ℚ (Set.range v) = ⊤) {n : ℕ}
    (h : Submodule.span ℚ (idealAux_16 v (n + 1)) = Submodule.span ℚ (idealAux_16 v n)) :
    Submodule.span ℚ (idealAux_16 v n) = ⊤ := by
  have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range v), ∀ m ∈ Submodule.span ℚ (idealAux_16 v n),
      y * m ∈ Submodule.span ℚ (idealAux_16 v n) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro m hm
      rw [← h]
      exact mulMemSubmod_39 v i hm
    | algebraMap q =>
      intro m hm
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ q hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [add_mul]
      exact Submodule.add_mem _ (hx m hm) (hy m hm)
    | mul x y _ _ hx hy =>
      intro m hm
      rw [mul_assoc]
      exact hx _ (hy m hm)
  have one_mem : (1 : K) ∈ Submodule.span ℚ (idealAux_16 v n) :=
    Submodule.subset_span (idealInclusion_6 v (Nat.zero_le n) (show (1 : K) ∈ idealAux_16 v 0 from rfl))
  rw [eq_top_iff]
  intro y _
  simpa using key y (hvAux ▸ Algebra.mem_top) 1 one_mem
/-- 化简左端为 ⊤。 -/ private lemma submodEqTop_23 {k : ℕ} (v : Fin k → K) (hvAux : Algebra.adjoin ℚ (Set.range v) = ⊤) :
    Submodule.span ℚ (idealAux_16 v (finrank ℚ K - 1)) = ⊤ := by
  have step : ∀ n, Submodule.span ℚ (idealAux_16 v n) = ⊤ ∨
      n + 1 ≤ finrank ℚ (Submodule.span ℚ (idealAux_16 v n)) := by
    intro n
    induction n with
    | zero =>
      right
      rw [show idealAux_16 v 0 = {1} from rfl, finrank_span_singleton one_ne_zero]
    | succ n ih =>
      by_cases htop : Submodule.span ℚ (idealAux_16 v (n + 1)) = ⊤
      · exact Or.inl htop
      right
      have hmono := Submodule.span_mono (R := ℚ) (idealInclusion_6 v n.le_succ)
      have hNeA : Submodule.span ℚ (idealAux_16 v n) ≠ ⊤ := fun h' =>
        htop (eq_top_iff.2 (h' ▸ hmono))
      rcases ih with ih | ih
      · exact absurd ih hNeA
      have hlt : Submodule.span ℚ (idealAux_16 v n) < Submodule.span ℚ (idealAux_16 v (n + 1)) :=
        lt_of_le_of_ne hmono fun h' => hNeA (submodEqTop_37 hvAux h'.symm)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  rcases step (finrank ℚ K - 1) with h | h
  · exact h
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (Submodule.span ℚ (idealAux_16 v (finrank ℚ K - 1)))
  have : 0 < finrank ℚ K := finrank_pos
  omega
/-- 估计 Real.log |(discr K : ℝ)| 的上界。 -/ private theorem finrankLeLog (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ)
    (hr : finrank ℚ K ≤ r) (hT : 0 ≤ T) (hu : IntermediateField.adjoin ℚ (Set.range u) = ⊤)
    (hT' : ∀ j, affineHeight (u j) ≤ T) :
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by
  classical
  set d := finrank ℚ K with hd
  have hd0Aux : 0 < d := finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0Aux
  choose n hn0Aux hnle hIsIntegralEqBy_2 using fun j => exists_nat_le_mulHeight₁ (u j)
  set v : Fin k → K := fun j => (n j : K) * u j with hvdef
  have hH : ∀ j, mulHeight₁ (u j) ≤ Real.exp (d * T) := by
    intro j
    have h := hT' j
    rw [affineHeight, div_le_iff₀ hdR] at h
    rw [← Real.exp_log (mulHeight₁_pos (u j))]
    exact Real.exp_le_exp.2 (by rw [← logHeight₁_eq_log_mulHeight₁]; linarith)
  set R := Real.exp (2 * d * T) with hSmEqMaxSm
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hvAux : ∀ (σ : K →+* ℂ) j, ‖σ (v j)‖ ≤ R := by
    intro σ j
    have h1 := normLeHeight_2 σ (u j)
    simp only [v, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc (n j : ℝ) * ‖σ (u j)‖ ≤ mulHeight₁ (u j) * mulHeight₁ (u j) :=
          mul_le_mul (hnle j) h1 (norm_nonneg _) (mulHeight₁_pos _).le
      _ ≤ Real.exp (d * T) * Real.exp (d * T) :=
          mul_le_mul (hH j) (hH j) (mulHeight₁_pos _).le (Real.exp_pos _).le
      _ = R := by rw [← Real.exp_add, hSmEqMaxSm]; ring_nf
  have hadj : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    have htop : Algebra.adjoin ℚ (Set.range u) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hu]
      rfl
    rw [eq_top_iff, ← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    have hnj : (n j : K) ≠ 0 := by exact_mod_cast hn0Aux j
    have : u j = ((n j : ℚ)⁻¹ : ℚ) • v j := by
      rw [Algebra.smul_def, hvdef]
      simp only [map_inv₀, map_natCast]
      field_simp
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _
  obtain ⟨t, htsAux, hspanA, hli⟩ := exists_linearIndependent ℚ (idealAux_16 v (d - 1))
  have hspan' : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → K)) := by
    rw [Subtype.range_coe, hspanA, submodEqTop_23 v hadj]
  let b := Basis.mk hli hspan'
  have : Finite t := Module.Finite.finite_basis b
  let : Fintype t := Fintype.ofFinite t
  have hIntegralClosureMvPoly : ∀ i, IsIntegral ℤ (b i) := fun i => by
    rw [Basis.mk_apply]
    exact isIntegralAux_139 (fun j => hIsIntegralEqBy_2 j) (htsAux i.2)
  have hNormEq_11 : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ R ^ d := fun i σ => by
    rw [Basis.mk_apply]
    exact (normLePow_28 hR σ (hvAux σ) (htsAux i.2)).trans (pow_le_pow_right₀ hR (Nat.sub_le d 1))
  have hdisc := discrFinrank_2 b hIntegralClosureMvPoly hNormEq_11
  have hpos : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have diffExp := Real.log_le_log hpos hdisc
  have e1 : Real.log (((d.factorial : ℝ) * (R ^ d) ^ d) ^ 2) =
      2 * (Real.log d.factorial + d * d * (2 * d * T)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      hSmEqMaxSm, Real.log_exp]
    push_cast
    ring
  rw [e1] at diffExp
  have hdr : (d : ℝ) ≤ r := by exact_mod_cast hr
  have hfac : Real.log d.factorial ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le hr)
  have hLogEq_29 : 0 ≤ Real.log r.factorial :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r))
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd0Aux
  have hsq : (d : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hdR.le hdr 2
  have hA : 4 * d * T * (d : ℝ) ^ 2 ≤ 4 * d * T * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hB : 0 ≤ ((d : ℝ) - 1) * Real.log r.factorial := mul_nonneg (by linarith) hLogEq_29
  calc Real.log |(discr K : ℝ)| ≤ 2 * (Real.log d.factorial + d * d * (2 * d * T)) := diffExp
    _ ≤ d * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by nlinarith
/-- 证明 Real.log r.factorial ≤ (r : ℝ) ^ 2。 -/ private theorem logBd38 (r : ℕ) : Real.log r.factorial ≤ (r : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have hr : (0 : ℝ) < r := by exact_mod_cast hr0
    calc Real.log r.factorial ≤ Real.log ((r : ℝ) ^ r) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow r)
      _ = r * Real.log r := Real.log_pow _ _
      _ ≤ r * r := mul_le_mul_of_nonneg_left (by have := Real.log_le_sub_one_of_pos hr; linarith) hr.le
      _ = (r : ℝ) ^ 2 := by ring
/-- 由生成元的高度及次数上界估计其生成的数域的对数判别式。 -/ theorem generatedFieldDiscriminant : GeneratedFieldDiscriminant := by
  intro r K _ _ k u T hr hT hu hT'
  refine (finrankLeLog r K k u T hr hT hu hT').trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith [logBd38 r]
end Corollaries.SumProduct.ExplicitConstantsForm
end

/- P.M41827 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset
open scoped Pointwise Classical
/-- 常值单元组的和就是给定元素。 -/ private theorem aSubsetSums {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ sums 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩
/-- 常值单元组的积就是给定元素。 -/ private theorem aSubsetProds {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ prods 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩
/-- 将一个新元素置于元组首位，得到多一项的和。 -/ private theorem sumsInclusion {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + sums j A ⊆ sums (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i
/-- 将一个新元素置于元组首位，得到多一项的积。 -/ private theorem prodsInclusion {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * prods j A ⊆ prods (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i
/-- 用所有元组的数量控制不同和的数量。 -/ private theorem sumsLePow {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(sums j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)
/-- 用所有元组的数量控制不同积的数量。 -/ private theorem prodsLePow {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(prods j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)
/-- 非空集合的任意重和集非空。 -/ private theorem sumsAux {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (sums j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _
/-- 非空集合的任意重积集非空。 -/ private theorem prodsAux {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (prods j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _
/-- 扩大原集合时多重和集不会缩小。 -/ private theorem sumsBound {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    sums h A ⊆ sums h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)
/-- 扩大原集合时多重积集不会缩小。 -/ private theorem prodsInclusion_2 {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    prods h A ⊆ prods h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)
/-- 非零元的有限乘积仍然非零。 -/ private theorem prodsNotMem {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ prods j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i
/-- 归纳累乘逐级增长因子，指数损失随步数相加。 -/ private theorem powBoundAux_1263 {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hstepA : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro hAlgebraMapEqJInv
    have hexpAux : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [hexpAux, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (hstepA j hj (by omega)).le
/-- 若终值太小，则至少有一步的增长倍率不超过指定幂。 -/ private theorem oneLePow_37 {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := powBoundAux_1263 (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have hLtOfLtOfLeEq_3 : (0 : ℝ) < h := by exact_mod_cast hh
  have hexpAux : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε hLtOfLtOfLeEq_3.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn hexpAux).trans hfh)) (lt_irrefl _)
/-- 若两个终值都偏小，分别找出和与积增长不足的步数。以原集合基数的 h 次幂为规模应用三集合定理，导出矛盾。 -/ private theorem powLeMax_57 {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        (#A) ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have hn0Aux : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  -- 和与积可以在不同的步数增长不足，分别记为 j 与 k。
  obtain ⟨j, hj1, hAlgebraMapEqJInv, hjs⟩ := oneLePow_37 hn1 hε.le (fun j => (#(sums j A) : ℝ))
    (by exact_mod_cast card_le_card (aSubsetSums A)) (by omega) hs
  obtain ⟨k, hk1Aux, hLogEq_7, hkp⟩ := oneLePow_37 hn1 hε.le (fun j => (#(prods j A) : ℝ))
    (by exact_mod_cast card_le_card (aSubsetProds A)) (by omega) hp
  have hpowA : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  -- 两个步数都小于 h，所以三集合定理中可统一用原集合基数的 h 次幂作为 N。
  have key := hN₀ F hd A (sums j A) (prods k A) (#A ^ h) hA (sumsAux hA j) (prodsAux hA k) h0
    (prodsNotMem h0 k) hpowA ((sumsLePow A j).trans (Nat.pow_le_pow_right hA.card_pos hAlgebraMapEqJInv.le))
    ((prodsLePow A k).trans (Nat.pow_le_pow_right hA.card_pos hLogEq_7.le)) (hN.trans hpowA)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have listHeightLog : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hn0Aux.le]
    congr 1
    field_simp
  have hstepA : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0Aux, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + sums j A) : ℝ) ≤ #(sums (j + 1) A) := by
      exact_mod_cast card_le_card (sumsInclusion A j)
    have : (#(sums (j + 1) A) : ℝ) ≤ #A * #(sums j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hstepA] at hjs
      linarith
    linarith
  · have hsub : (#(A * prods k A) : ℝ) ≤ #(prods (k + 1) A) := by
      exact_mod_cast card_le_card (prodsInclusion A k)
    have : (#(prods (k + 1) A) : ℝ) ≤ #A * #(prods k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hstepA] at hkp
      linarith
    linarith
/-- 将精度分母乘以 h² 并删去零。小集合用非空性，大集合用逐级增长，最后以因子二的 h 次幂补偿删零损失。 -/ theorem manyFoldTransfer : ManyFoldTransfer := by
  intro N₀ hOneLeRpowEq hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with univErase_21
  obtain ⟨ε', logHeightAux_21⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [logHeightAux_21, univErase_21]; positivity
  have hSubMemPow_2 : ε' ≤ 1 := by
    rw [logHeightAux_21, univErase_21, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hPiFinsetNonempty : ε' ≤ ε := logHeightAux_21.le
  -- 把精度分母扩大 h² 倍，其中一个因子 h 来自 N 的选择，另一个来自逐级累乘。
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have hAddEqSubAddCancel : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast hAddEqSubAddCancel
    have listHeightLog : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, logHeightAux_21, univErase_21]; field_simp
  set M : ℕ := N₀ d n' with hMdefA
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        (#A) ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hOneLeRpowEq d n'
  have hM0Aux : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have hLe_88 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (sumsAux hA h).card_pos)
    -- 删零后若未达到门槛，使用和集非空。否则应用不含零时的增长估计。
    rcases lt_or_ge #(A.erase 0) M with finsuppSingle_53 | exp151
    · have phiAux_4 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) phiAux_4 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have hLeMaxRightEq_13 : 1 ≤ #(A.erase 0) := (hOneLeRpowEq d n').trans exp151
      have hA' : (A.erase 0).Nonempty := card_pos.mp hLeMaxRightEq_13
      have key := powLeMax_57 hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        exp151
      have hmono : max (#(sums h (A.erase 0)) : ℝ) (#(prods h (A.erase 0)) : ℝ) ≤
          max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sumsBound (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (prodsInclusion_2 (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have hexpAux : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 hexpAux).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

end
