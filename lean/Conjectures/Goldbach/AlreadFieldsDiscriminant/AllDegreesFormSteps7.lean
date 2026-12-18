import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ArtinHasseExponentials2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M95644 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
namespace RangeInclusionDepDepData
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 由h1推出rangeInc的上界。 -/
theorem rangeInclusionLePow {l : ι} (hτ : τ l ≤ 1) : rangeInc K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)
/-- 由线性关系推出幂至少为一。 -/
theorem oneLeRangeInclusion {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧
      rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, rangeInclusionLePow hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]
/-- 由定义得所需的c存在。 -/
theorem rangeInclusionEqAdd (l : ι) : ∃ c, rangeInc K τ l = c + 1 := ⟨_, rfl⟩
/-- 用外延性验证和式恒等式。 -/
theorem depEqInl_2 (β : InrD dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])
/-- 验证和式恒等式。 -/
theorem topSubmatrixEq {β β' : InrD dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [zModGtSub, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [zModGtSub] at h
  | _ + 1, 0, _, _, h => by simp [zModGtSub] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi),
        depEqInl_2 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩
/-- 验证zModGtSub不等。 -/
theorem depNeInr (β β' : InrD dep) : ∀ i, zModGtSub K dep β i ≠ .inr (β', true)
  | 0 => by simp [zModGtSub]
  | _ + 1 => by simp [zModGtSub]
/-- 验证logLeRk2恒等式。 -/
theorem depEqAdd_2 (β : InrD dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) =
    K.realAux_5 + i * K.L
  | 0, _ => by simp [zModGtSub, logLeRk2]
  | i + 1, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi)]
    rfl
/-- 验证depAux_5恒等式。 -/
theorem depEq_40 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) =
        dep3 (G.InrD.matDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ (hi.trans (rangeInclusionLePow (hτ _))))]
    exact if_pos hi
/-- 改写后证明aevalEqCoeff恒等式。 -/
theorem depEq_44 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j := by
  obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
  have hBddDeg3 : c ≤ K.Q ^ 13 := by
    have := rangeInclusionLePow (K := K) (hτ (G.InrD.submatId β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aevalEqCoeff K dep τ (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = _
  rw [hc, depEqInl_2 β hBddDeg3]
  exact if_pos hc.ge
/-- 分情形证明dep3恒等式。 -/
theorem depAux_47 {o : ℕ} (ho : o < n) (i : ℕ) : (dep3 (n := n) o i : Fin n → ℝ≥0) =
    infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
/-- 改写后证明SubMem。 -/
theorem depAux_60 (hS : DepTauDep K dep τ) (β : InrD dep) (i : ℕ) :
    SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i) := by
  have ho : G.InrD.matDep β < n := lt_of_lt_of_le β.2 (hS.hDepPos (G.InrD.submatId β)).2
  rw [depAux_47 ho, depAux_47 ho]
  exact leLtOrGe _ i
/-- 改写后证明Function.Injective。 -/
theorem injectiveDep_2 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (algMap K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) = zModGtSub K dep β' (rangeInc K τ (G.InrD.submatId β')) at h
    rw [(topSubmatrixEq (rangeInclusionLePow (hτ _)) (rangeInclusionLePow (hτ _)) h).1]
  · exact absurd h (depNeInr (K := K) β β' (rangeInc K τ (G.InrD.submatId β)))
  · exact absurd h.symm (depNeInr (K := K) β' β (rangeInc K τ (G.InrD.submatId β')))
  · change (Sum.inr (β, true) : toLexA K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]
/-- 改写后证明depAux_19等条件同时成立。 -/
theorem depEqZero_8 (ω : ι → ℝ≥0) :
    (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
      show depAux_19 K dep τ ω (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = polyMvP K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := algMap K dep τ) (β, true))).elim
/-- 由整数约束推出基数的上界。 -/
theorem cardBound_58 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    Fintype.card (toLexA K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (mat2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.powBoundAux_13 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (InrD dep) * 2 ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) + Fintype.card (InrD dep) * 2 =
      Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := by ring
  simp only [toLexA, DepMatrixCarrier, mat2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩
/-- 化简后证明dep3的上界。 -/
theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 逐步推得和式的上界。 -/
theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (dep3 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => depLeAdd_2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp
/-- 由线性关系推出和式的上界。 -/
theorem depLePow_4 (hN : K.LamLowDepData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (dep3 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := depLeAdd (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.addBoundPowPosLe
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith
/-- 逐步推得和式的上界。 -/
theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 分情形证明和式的上界。 -/
theorem depLePow_6 (hN : K.LamLowDepData) (y : DepMatrixCarrier K dep) : ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId y.1)
  · simp only [rangeInclusionDep, if_pos hc]
    exact depLePow_4 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [rangeInclusionDep, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 验证和式的上界。 -/
theorem depLePow_3 (hN : K.LamLowDepData) : ∀ x : toLexA K dep, ∑ j, (depAux_5 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => depLePow_6 hN y
  | .inr (β, false) => depLePow_4 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 验证和式的上界。 -/
theorem depLePow_5 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : mat2 dep, ∑ j, (polyMvP K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · simp only [polyMvP, if_pos hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polyMvP, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 由线性关系推出幂的上界。 -/
theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring
/-- 由线性关系推出dep。 -/
theorem depAux_59 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixEq hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x := depEqInl_2 x.1 (Nat.le_of_lt_succ x.2.2)
  hDepEqAdd β i hi := depEqAdd_2 β i hi
  hDepEq_2 β i j hi := depEq_40 hS.tau β i j hi
  hDepEqTop β j := depEq_44 hS.tau β j
  lamBound_6 β i := depAux_60 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))) = false
      cases rangeInc K τ (G.InrD.submatId β) <;> rfl
    | (_, true) => rfl⟩
  injectiveAux_2 := injectiveDep_2 hS.tau
  hDepEq ω := depEqZero_8 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := cardBound_58 hN hS
    have dep131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hLe_4])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans dep131, h2.trans dep131, h3.trans dep131⟩
  size x := by
    have hzs := hN.logDetEqMax
    have hJA : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.valuePos_3.le (hN.powBd2 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.logDetEqMax.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.realAux_2 ≤ K.realAux_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.realAux_2 ≤ K.realAux_5 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.realAux_5 = K.realAux_5 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)
end RangeInclusionDepDepData
/-- 由hN推出该结论。 -/
theorem depAux_33 : DepCondHeightTransferCond_3 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depAux_59 hN hS
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
/-- 改写后证明step的上界。 -/
private theorem sLeStep_4 {L : Type*} [CRL L] (c : ℝ≥0) (x : L2F L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3, L2F.stepEqBot]
    simp
  · rw [L2F.stepBd hc, zero_div]
    exact h
/-- 改写后证明APF.RMA.box的上界。 -/
private theorem sLeStep_3 {L : Type*} [CRL L] (x y : L2F L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ ((APF.RMA.box (x) (y))).step 0 := by
  have h := L2F.stepBd6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h
/-- 用外延性验证和式至多为一。 -/
private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
/-- 分情形证明G.wt恒等式。 -/
private theorem depInsert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : InrD dep → ℝ≥0) (c : InrD dep) (s : Finset (InrD dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionLeft2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp
/-- 用归纳法证明所需的y存在。 -/
private theorem sLeStep_5 {A : SmMask} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → sm16}
    {w : mat2 dep → 𝒜 → A.psIdl} (hR : MonoSubgroupEquivLocBotData K F w) (hfr : ∀ P, MatrixCond_2 P w) (x : InrD dep → A.M.F)
    (r : InrD dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.ssrMvP F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (InrD dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.ssrMvP F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (InrD dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [L2F.stepEqBot]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.ssrMvP F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(APF.RMA.box ((r c : ℝ≥0) • x c) (y)), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
/-- 由线性关系推出和式至多为一。 -/
private theorem depLeOne {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : InrD dep → ℝ≥0) (α : mat2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sumLeOne_2 n (G.InrD.matDep α.1))
  obtain ⟨β, optionLeft2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp
set_option maxRecDepth 4096 in
/-- 分情形证明DepCondCond_16。 -/
theorem depMatrix_2 : DepCondCond_16 := by
  intro finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hN hS V t ht
  have injectiveAlgebraMap_25 := liouvilleAux K dep τ hN hS
  have hR : MonoSubgroupEquivLocBotData K a.F (K.mvPIffEval (mat2 dep)) := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have hw : ∀ P, MatrixCond_2 P (K.mvPIffEval (mat2 dep)) := ((liouvilleAux_6 K).1 (mat2 dep)).frame
  have hMatrixBound_9 : Fintype.card (mat2 dep) ≤ K.Q ^ 15 := injectiveAlgebraMap_25.card.2.2
  have hCardEqBy_41 : Fintype.card (InrD dep) ≤ K.Q ^ 15 := by
    have h := hMatrixBound_9
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hXEq_2
  have hN1 : 1 ≤ N := hN.oneLePow 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hPowEqBy_81 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.powBoundAux_13 (i := 20) (j := 21) (by norm_num)
    omega
  have hCardEqBy_60 : (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (InrD dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.powBoundAux_13 (i := 15) (j := 16) (by norm_num)
      have := hN.oneLePow 15
      omega
    calc (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hPowEqBy_81
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have hPowEqLeTrans_18 : Fintype.card (InrD dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : InrD dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.tiA 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep_5 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.tiA 60) (hN.valPos4 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hPowEqLeTrans_18)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.tiA 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isIntegralAux_183 := hR.smul _ _ _ _ _ N hxt
    have evalEqZero_3 : K.S.GradedFam a.F ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hN).2 a.F a.wittVec4 a.hElimGt hMatrixBound_9).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (liouvilleAux_3 K hN a.F _ _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isIntegralAux_183 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (finishAux_9 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (depLeOne N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hMatrixBound_9
    set u := K.tiA 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powEq_4 (a := 10) (i := 0) (j := 10) rfl, RealDep.LamLowDepData.lamEq_3]
    have hDepBound : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : mat2 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hMulEq_110 : (N : ℝ) * K.tiA 60 = K.tiA 40 := by
      rw [hXEq_2, Nat.cast_pow]
      exact hN.powEq_4 (a := 20) rfl
    have hPowEqPowEq_5 : (K.Q : ℝ) ^ 15 * K.tiA 40 = K.tiA 25 := hN.powEq_4 (a := 15) rfl
    have hUnivEqHcard : (Fintype.card (InrD dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hE : ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.tiA 60 + 1) ≤
        K.tiA 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hMulEq_110, ← hPowEqPowEq_5]
      have := mul_le_mul_of_nonneg_right hUnivEqHcard (by linarith [hN.valPos4 40] : (0 : ℝ) ≤ K.tiA 40 + 1)
      linarith
    have hOrderBound : K.tiA 40 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have memComplSingletonIff_5 : K.tiA 25 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have hPowEq_179 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.oneLeLam 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDle : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hPowEq_179
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.tiA 60 + ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.tiA 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hMulEq_110] at hLogEqHdist
      rw [hMulEq_110] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos]
    have real33 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hXEq_2, Nat.cast_pow]
    rw [real33]
    exact hDle
  ·
    refine sLeStep_4 _ _ (hstepA S fun b _ => ?_)
    have h := hS' b
    have hvalAux : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.subMemL 0 (Pi.single b 1) 0) := by
      change A.cardPos2 (a.mv 0) _ = _
      rw [a.exFilter]
      exact A.arActA.one Unit _
    rw [hvalAux] at h
    have hl : (0 : ℝ) ≤ (V.subMemL 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subA 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M82094 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
namespace ToBlocksCond
/-- 由整数约束推出所需的b₀存在。 -/
private theorem existsDepSubmatrixEq {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : InrD dep, G.InrD.submatId b₀ = l ∧ G.InrD.matDep b₀ = 0 ∧ ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl
/-- 分情形证明dep3恒等式。 -/
private theorem depAux_47 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
variable {A : SmMask} {n : ℕ}
/-- 化简后证明和式恒等式。 -/
private theorem addNeRat (K : RealDep A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
/-- 化简后证明K.val为零。 -/
private theorem valEqZero2 (K : RealDep A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [RealDep.val]
/-- 化简后证明K.val恒等式。 -/
private theorem singleEq_48 (K : RealDep A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.psIdl) := by
  simp [RealDep.val, Pi.single_apply, K.hMonEqOne]
/-- 分情形证明matrixAux_31恒等式。 -/
private theorem matrixEqMatrixDep {ι : Type} [DecidableEq ι] (K : RealDep A n) {dep : ι → ℕ} {l : ι}
    {b₀ : InrD dep} (hb₀ : G.InrD.submatId b₀ = l) (huniq : ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.psIdl) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hvalAux : K.val (z' l) = K.val (z l) + c) :
    matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (matrixDep_4 K dep z) = matrixDep_4 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [matrixAux_31, matrixDep_4, G.rkE]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [matrixAux_31, matrixDep_4, G.rkE, hb₀, hvalAux, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      have hNeA : ((b₀, false) : mat2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [matrixAux_31, matrixDep_4, G.rkE, hNeA, hoff _ hl]
/-- 由线性关系推出RLat.rel至多为一。 -/
private theorem relLeOne (X Y : A.M.Sub Unit) : RLat.rel X Y ≤ 1 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := CRL.leTopNonnegLe X
  have h₂ := CRL.padicNonneg (X ⊓ Y)
  rw [RLat.rel]
  linarith
/-- 由线性关系推出localHeight的上界。 -/
private theorem addBound_359 (house : NumberFieldExpCond_2) (K : RealDep A n) (hN : K.LamLowDepData) (c : K.C → ℤ) (X : ℝ)
    (hX : 0 ≤ X) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp X) :
    localHeight (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have isCoprimeIdeal_4 : 0 ≤ K.J / K.Q := div_nonneg hN.valuePos_3.le hN.starPos.le
  have htermA : ∀ I, localHeight ((c I : A.psIdl) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.psIdl) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (c I) X hX (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.psIdl) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.psIdl) * K.mon I)
    (X + K.J / K.Q) (by positivity) htermA).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpowA : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hpowA
    have hr := hN.field.2.1
    linarith
  simp only [RealDep.val]
  linarith
set_option maxRecDepth 4096 in
/-- 清分母后证明len的上界。 -/
private theorem lenLeMul {K : RealDep A n} (hN : K.LamLowDepData) {len G lieSubalgebraLieSpan r : ℝ}
    (hlen : len ≤ G * lieSubalgebraLieSpan * r) (hG0Aux : 0 ≤ G) (hGLeLam : G ≤ K.Q * K.lam) (hValueNonneg_92 : 0 ≤ lieSubalgebraLieSpan)
    (hlu : lieSubalgebraLieSpan ≤ K.realAux_2) (hr : r ≤ 1) : len ≤ 3 * K.tiA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have maxNonnegative_9 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.tiA 59 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 59).ne'
    field_simp
  have h₁ : G * lieSubalgebraLieSpan * r ≤ G * K.realAux_2 := by
    have := mul_le_mul_of_nonneg_left hlu hG0Aux
    have h0 : 0 ≤ G * lieSubalgebraLieSpan := mul_nonneg hG0Aux hValueNonneg_92
    nlinarith
  have h₂ : G * K.realAux_2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGLeLam maxNonnegative_9 (by linarith [hN.logDetEqMax.1]) (mul_nonneg hN.starPos.le hN.lamStrictBd.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (i := 2) (j := 59) (by norm_num)) hIdealEqBy.le
  have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
  linarith
/-- 由线性关系推出mid的上界。 -/
private theorem midLeMul {K : RealDep A n} (hN : K.LamLowDepData) {mid Lw rangeNatDegree_2 logDet hg lamBinEnt : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.tiA 4 ≤ Lw)
    (hAlgebraMapLeT : Lw * mid ≤ K.k * rangeNatDegree_2 - logDet + lamBinEnt) (hHL : K.k * (hg - 3 * K.tiA 9 * K.lam * K.J) ≤ logDet)
    (hDx : rangeNatDegree_2 ≤ hg + K.tiA 60 * K.lam * K.J) (hmgCore : lamBinEnt ≤ K.J) : mid ≤ 5 * K.tiA 5 * K.J := by
  have hValueEqZero_15 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hIdealEqBy := hN.valuePos_3
  have hprodA : K.tiA 4 * K.tiA 5 = K.tiA 9 * K.lam := RealDep.LamLowDepData.mulEqLam 4 5
  have hKBound_5 : K.J ≤ K.k * K.tiA 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.tiA 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.oneBound_7 (by norm_num))) hN.lamBound_3
    exact le_mul_of_one_le_left hIdealEqBy.le h₂
  have relIndexAux_2 : (K.k : ℝ) * (K.tiA 60 * K.lam * K.J) ≤ K.k * (K.tiA 9 * K.lam * K.J) := by
    have h₁ := hN.powLeLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBd.le) hIdealEqBy.le
    exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
  have hValueEqZero_19 := mul_le_mul_of_nonneg_left hDx hValueEqZero_15.le
  have primeFactorsAux_7 : (K.k : ℝ) * K.tiA 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.tiA 4 * mid ≤ (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) := by
    have e : (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) = 5 * (K.k * K.tiA 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.tiA 4 * (5 * K.tiA 5 * K.J) = 5 * (K.k * (K.tiA 4 * K.tiA 5) * K.J) by
        ring, hprodA]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valPos4 4))
/-- 清分母后证明hValuationEqEq_6的上界。 -/
private theorem primrecSuccNonneg_7 {K : RealDep A n} (hN : K.LamLowDepData)
    {hValuationEqEq_6 shapeAux_4 shapeAux_3 shapeAux_2 shapeAux_5 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : hValuationEqEq_6 ≤ shapeAux_4 + shapeAux_3) (t₂ : shapeAux_3 ≤ shapeAux_2 + shapeAux_5)
    (l₁ : shapeAux_4 ≤ G * r₁) (l₂ : shapeAux_5 ≤ G * r₂) (hmid : shapeAux_2 ≤ 5 * K.tiA 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.tiA 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (dBCore : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.tiA 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : hValuationEqEq_6 ≤ 3 * K.tiA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.powBd2 4).ne'
  have hAlgNeZero := hN.lamStrictBd.ne'
  have hr₁' : 2 * (2 * K.tiA 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.tiA 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at dBCore
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have realAux_73 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.starPos
    have := hN.lamStrictBd
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) realAux_73
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.tiA 3 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 3).ne'
    field_simp
    ring
  have hfin : 90 * K.tiA 3 * K.J + 5 * K.tiA 5 * K.J ≤ 3 * K.tiA 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)) hIdealEqBy.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 5) (by norm_num)) hIdealEqBy.le
    have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
    linarith
  linarith
end ToBlocksCond
set_option maxRecDepth 4096 in
/-- 分情形证明该结论。 -/
theorem varArithDep_8 : DepCondLiouvilleCond_6 := by
  intro house arithCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hDepPos_3 hvAux hu depShape hgQCore hG₁ hG₂ hs
  obtain ⟨b₀, hSigAux_3, hSigAux_4, hSigAux_5⟩ := ToBlocksCond.existsDepSubmatrixEq hDepPos_3
  have hsbAux : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigAux_3]
    · have hFalseEq_2 : G.InrD.submatId β ≠ l := fun h => hβ (hSigAux_5 β h)
      simp [hβ, hFalseEq_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : InrD dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbAux β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlEq_28 : DepCond_2 s (0 : InrD dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbAux b₀]; simp)⟩
  have mk := arithCond K hN
  obtain ⟨-, hframe⟩ := liouvilleAux_6 K
  have bGt := K.S.bGt
  obtain ⟨hFilterGt, hRep_4, hDx, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, APF.ResGeo.Loc (a.F α) := a.hElimGt.1
  have hQPos := hN.starPos
  have hIdealEqBy := hN.valuePos_3
  have hk2Aux : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hkAux : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkAux
  have hExpEqNodes : (K.k : ℝ) ≤ Real.exp K.realAux_2 := hN.nodes.2.2.2.2.1
  have hRealEqBy_4 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hIdealEqBy.le (hN.powBd2 12)
      (hN.relLe (i := 12) (j := 60) (by norm_num))
    linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have hsigAux : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBd]
  have hSigPosEq := hN.sigPosAux
  have hGLeLam : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hgQCore hsigAux hSigPosEq.le hQPos.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hvAux (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hBGtEq_8 := bGt.len.le a.q (u ^ G₀)
  have hSubAux : ∀ X Y : A.M.Sub Unit,
      A.B.indepCondNorm a.q (u ^ G₀) X Y ≤ G₀ * normFinrank u * RLat.rel X Y := by
    intro X Y
    rw [← depShape]
    exact (hBGtEq_8 X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.UnifDiff z' → ExpLogCond K a.q a.PrimrecConstCond 2 z' := by
    intro z' h l' I
    have h₁ := h l' I
    have h₂ : (0 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      positivity
    simp only [Nat.cast_one, one_mul] at h₁
    push_cast
    linarith
  have hValueNonneg_92 : 0 ≤ normFinrank u := (house u 0).1
  let toSubmAux : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let ValRingRelativeInequality : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have inlInr : ∀ v, ValRingRelativeInequality v ≠ 0 := fun v => by simp only [ValRingRelativeInequality]; omega
  by_cases elimNode : ∃ v, -K.val (z l) = ((ValRingRelativeInequality v : ℤ) : A.psIdl)
  ·
    obtain ⟨v, hv'⟩ := elimNode
    have hval' : K.val (z l) = ((-(ValRingRelativeInequality v) : ℤ) : A.psIdl) := by rw [Int.cast_neg, ← hv', neg_neg]
    have finsuppSingle_53 : normFinrank u ≤ K.realAux_2 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (-(ValRingRelativeInequality v)) K.realAux_2 (by linarith [hN.logDetEqMax.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [ValRingRelativeInequality]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hval'] at h₁ h₂
      linarith
    exact ToBlocksCond.lenLeMul hN (hSubAux _ _) (Nat.cast_nonneg G₀) hGLeLam hValueNonneg_92 finsuppSingle_53
      (ToBlocksCond.relLeOne _ _)
  simp only [not_exists] at elimNode
  have hzvCore : ∀ v, ExpLogCond K a.q a.PrimrecConstCond 2 (toSubmAux v) := by
    intro v l' I
    have h₁ := hz l' I
    have hq1Aux : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.realAux_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hRealEqBy_4
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((toSubmAux v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [toSubmAux, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by linarith
  have hToSubmEqAdd : ∀ v, K.val (toSubmAux v l) = K.val (z l) + ((ValRingRelativeInequality v : ℤ) : A.psIdl) := by
    intro v
    simp only [toSubmAux, ValRingRelativeInequality, Pi.add_apply, Pi.single_eq_same]
    rw [ToBlocksCond.addNeRat, ToBlocksCond.singleEq_48]
  have hpullCore : ∀ v, saMvP (submAux_21 (a.mv (toSubmAux v)) a.F) (eNNRealId (matrixDep_3 K dep (toSubmAux v)) a.F) K.π ∧
      TopBotCond (matrixDep_3 K dep (toSubmAux v)) (K.mvPIffEval (mat2 dep))
        (matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true))
          (fun _ => ((ValRingRelativeInequality v : ℤ) : A.psIdl)) (matrixDep_4 K dep z)) := by
    intro v
    refine ⟨a.submMatrixDep _ (hzvCore v), ?_⟩
    have hp := (hframe dep (toSubmAux v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (toSubmAux v) _ (fun l' hl' => by
      simp [toSubmAux, Pi.single_eq_of_ne hl']) (hToSubmEqAdd v)]
  have hilAux : SubMem (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) := by
    have ho : G.InrD.matDep b₀ < n := by rw [hSigAux_4]; exact hN.nStrictBound
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, dep3, hSigAux_4, hsbAux]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) 0 := by
      funext j
      simp [G.wt, dep3, hSigAux_4]
    rw [e₁, e₀, ToBlocksCond.depAux_47 ho, ToBlocksCond.depAux_47 ho]
    exact leLtOrGe _ 0
  obtain ⟨C, hCD, hLiouvilleMatrix⟩ := liouvilleAux_29 K hN a.F (K.mvPIffEval (mat2 dep)) (matrixDep_4 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) ValRingRelativeInequality (fun v => a.mv (toSubmAux v)) (fun v => matrixDep_3 K dep (toSubmAux v))
    hloc (by simp) hilAux (fun v w h => by simpa [ValRingRelativeInequality, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [ValRingRelativeInequality]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hFilterGt hRep_4 (fun P => (hframe dep z z).2.2.2.2.1 P) hpullCore
  have hUnfoldEq_3 : localHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hShape_2 : ∀ v, (0 : A.psIdl) ≠ ((ValRingRelativeInequality v : ℤ) : A.psIdl) := fun v h => by
    have h' : ((ValRingRelativeInequality v : ℤ) : A.psIdl) = 0 := h.symm
    exact inlInr v (by exact_mod_cast h')
  have logAux_150 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hMulEqBy_89 : localHeight (K.val (z l)) ≤ 3 * K.J := by
    have hX : 0 ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by positivity
    have hb := ToBlocksCond.addBound_359 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
      rwa [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq _)])
    have h₁ := (a.valuationBound l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hIdealEqBy.le (by norm_num) hN.leTransOnePosLe
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hIdealEqBy.le hQPos
        (by simpa using hN.relLe (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.powBd9
      have := hN.powLeF (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.leTransOnePosLe]
    linarith
  have logNumberField_4 : normFinrank u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hAddZeroEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hUpdateEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, ToBlocksCond.valEqZero2, add_neg_cancel])
  have hlhs : localHeight (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hMulEqBy_89
  have hFinrankEqGeDep := hLiouvilleMatrix 0 hUnfoldEq_3 hShape_2
  rw [hAddZeroEq_3] at hFinrankEqGeDep
  have hFrameGeDep := hLiouvilleMatrix (-K.val (z l)) hlhs elimNode
  rw [hUpdateEq_3] at hFrameGeDep
  have hcondCore : ∀ β, s β ≤ (0 : InrD dep → ℝ≥0) β ∨
      Function.update z l 0 (G.InrD.submatId β) = (0 : ι → K.C → ℤ) (G.InrD.submatId β) := by
    intro β
    by_cases hβ : G.InrD.submatId β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hDepEqBy_2 := liouvilleAux_9 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hcondCore hFrameGeDep
  have rk := liouvilleAux_2 K hN a.F (matrixDep_4 K dep z)
  have finrankIntermediateField := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have bMemV := liouvilleAux_2 K hN a.F (matrixDep_4 K dep 0)
  have hHframeEq := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hHframeEq
  have hback := rk.back (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (K.mvPIffEval (mat2 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.submMatrixDep z (hadm2 z hz)) ((hframe dep z z).2.2.1) hHframeEq hFinrankEqGeDep
  have hExpPosEq_2 : (K.k : ℝ) * (2 * K.tiA 60) ≤ K.k * K.tiA 50 := by
    have h₁ := hN.mulBoundAux_6 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.tiA 60) ≤ K.k * K.tiA 52 := by
    have h₁ := hN.mulBoundAux_6 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundAux_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := liouvilleAux_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.fiber 0) hkAux hwk
    (finrankIntermediateField.mono _ _ _ _ _ _ _ _ hback hExpPosEq_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (C.fiber 0) hFinrankEqGeDep.1.1).1] at hHL
  have hce := hN.mulBoundAux_13
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := bGt.evalEqMap.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.tiA 4⌉₊)
    ((K.k : ℤ) * V.subMemL s 0 b - ((K.k * ⌈K.tiA 4⌉₊ : ℕ) : ℤ)) hk2Aux (neg_ne_zero.2 hvAux)
    (dvd_neg.2 hu) inlInr elimNode (Nat.mul_pos hkAux hce.2.2.1)
  have hSLeMul_2 : ∑ v, A.D (a.mv (toSubmAux v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hSLeMul_2] at hAlgebraMapLeT
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMemL s 0 b - (K.k : ℤ) * (⌈K.tiA 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMemL s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMemL s 0 b : ℝ) - (K.k : ℝ) * (⌈K.tiA 4⌉₊ : ℝ) < c := by
    exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMemL s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalEq_42 : -(⌈K.tiA 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMemL s 0 b ∧
      (c : ℝ) / K.k - V.subMemL s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMemL s 0 b = ((c : ℝ) - K.k * V.subMemL s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMemL s 0 b| ≤ 2 * K.tiA 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hce.2.1]
  have hw₁ := V.subA s 0 b
  have hw₂ := V.subA s 0 (b - g)
  have hSigEq : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hSigEqBy : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMemL s 0 (b - g)| ≤
      5 * K.tiA 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [hSigEq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.oneBound_7 (i := 4) (by norm_num)
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := liouvilleAux_20 a hN shape K.k 2 z s 0 (C.fiber 0) c (V.subMemL s 0 b) (2 * K.tiA 4) hkAux hInlEq_28
    (rk.mono _ _ _ _ _ _ _ _ hFinrankEqGeDep hMulEqBy_21 (by norm_num) le_rfl) hSubMembershipEqBy
  have ts₂ := liouvilleAux_20 a hN shape K.k 2 0 s 0 (C.fiber (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.subMemL s 0 (b - g)) (5 * K.tiA 4) hkAux hInlEq_28
    (bMemV.mono _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigEq] at ts₂
  have hadm0 : a.UnifDiff 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeEq_2 := ((liouvilleAux_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlEq_28⟩).1
  have hShapeEq := ((liouvilleAux_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlEq_28⟩).1
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ hShapeEq_2 ts₁ hPowEqBy_38.1
  have dBCore := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ ts₂ hShapeEq hPowEqBy_38.2
  have hmid := ToBlocksCond.midLeMul hN (by exact_mod_cast hkAux) (hBGtEq_8 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hValueEqZero_15.le) hAlgebraMapLeT hHL hDx
    hN.nodes.2.2.2.2.2.1
  have hLamEq_34 : (G₀ : ℝ) * normFinrank u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGLeLam logNumberField_4 hValueNonneg_92 (mul_nonneg hQPos.le hN.lamStrictBd.le)
  have hd₁ := RLat.relBd10 (V.val ⟨z, s, 0, b⟩) ((C.fiber 0).step c)
  have hd₂ := RLat.relBd10 ((C.fiber (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact ToBlocksCond.primrecSuccNonneg_7 hN (bGt.len.triA _ _ _ _ _ huG) (bGt.len.triA _ _ _ _ _ huG)
    (hSubAux _ _) (hSubAux _ _) hmid hLamEq_34 (RLat.relNonneg _ _) (RLat.relNonneg _ _) hd₁ hd₂
    dA dBCore
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M14574 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_2
/-- 用外延性验证IsUnit。 -/
theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeA : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeA)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _
end DepPrimesCond_2
/-- 用反证法证明DepCondCond_6。 -/
theorem varArithDep_4 : DepCondCond_6 := by
  intro parAux_21 hDepEq_6 coeUnitOfCoprime shiftAux_6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar,
    -, -, -, -, submCond_68, -, varArithVar_2, -⟩ := arithElimInr
  have hFilterEq_6 : UnivFilterH.NeZeroSubmCond_3 := UnivFilterH.WinWt.FilterPrimesPrimes.existsDisjointRenaming_2 arithElimInr
  have pderivGt := hDepEq_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  let e₀ : mat2 dep × K.C ↪ toLexA K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have elimAux_171 : LocMes (R.Z ∘ e₀) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr)) 0 :=
    hDep_7 R.Z (K.filterAux_4 (logLeRk2 K dep)) 0 R.hElimGt e₀
  have hfam := ((shiftAux_6 K hN).2 (R.Z ∘ e₀) (logLeRk2 K dep ∘ Sum.inr) elimAux_171 pderivGt.card.2.2).1
    (fun α => (pderivGt.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : mat2 dep × K.C → sm16 := fun β ω => eNNRealId (powNeZero (depAux_8 K dep τ u)) R.Z (algMap K dep τ β.1, β.2) ω
  have hDepGt : saMvP L (submAux_21 g R.F) (K.π / 4) :=
    submCond_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : mat2 dep × K.C) v => v (algMap K dep τ β.1, β.2))
  change K.S.EvalGtNcard 1 _
  refine (parAux_21 K.S).mono ((parAux_21 K.S).ne q) le_rfl fun P hP realAux_31 => ?_
  obtain ⟨E₀, dist12⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hFilterEq_6 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsOnInr α.1 α.2) R.disjointSpan dist12
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    DepPrimesCond_2.isUnitZMod_3 realAux_31 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : InrD dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepEq_3 u β).choose
  let Y : ResGeo.ExpDep.SzCarrier2 R.I → K.C → DepMatrixCarrier K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extendZero R.I c)
  let w : mat2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rangeInc K τ (G.InrD.submatId α.1.1)
  let s : ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : ResGeo.ExpDep.SzCarrier2 R.I →
      (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁ : mat2 dep × K.C → MSS → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.hDepEq_3 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (ResGeo.smSz R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResGeo.smSz R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (ResGeo.smSz R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((depAux_8 K dep τ u (fun α => R.Z (α, I) ω) (algMap K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (ResGeo.smSz R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hCoeffMemBd : ZModCond ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monicAux_35 : ZModCond ((P.1 : ℕ) ^ n) (submAux_21 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    resAux_22 _ _ _ E₁ _ (K.π / 4) hCoeffMemBd hDepGt
  have hloc : ∀ β, Loc (submAux_21 g R.F β) := fun β => (R.hElimGt.1 (algMap K dep τ β.1, β.2)).locA g
  have hMonoEq := hVarArithVar _ (submAux_21 g R.F) E₁ _ monicAux_35 hloc g⁻¹
  have hback : submAux_21 g⁻¹ (submAux_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoEq
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithVar_2 _ _ _ _ _ hMonoEq (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => moveVar g ((fun α => moveVar g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace ExplicitInequalitiesCond
variable {A : SmMask} {q : Nat.Primes}
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_265 (midpoint : PlaceMatrixCond) {c : ℝ} (domDeg : PrimesSubgroupEquivPolyData A c) {U T : A.M.F} {h : APF.Ultralimits.sgEquiv}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.IsFinGenerated U) (lab : BinFm.IntStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.negShift ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.scalarIm q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarIm q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.negShift ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ * μ) • ((APF.RMA.box (U) (h • U))))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.negShift := mul_nonneg μ.2 (valNN _)
  have constZeroA : 0 ≤ B := s0.trans hB
  have exMatFull : ∀ y z : A.M.F, (A.natNeEval2 q).isUnitIffEval (h • y) = h • (A.natNeEval2 q).isUnitIffEval y ∧
      (A.natNeEval2 q).b (h • z) (h • (A.natNeEval2 q).isUnitIffEval y) = (A.natNeEval2 q).b z ((A.natNeEval2 q).isUnitIffEval y) :=
          fun y z => A.placeEq q h y z _
  have norm : radius (h • U).negShift = radius U.negShift := by
    rw [← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, (exMatFull U U).1,
        ← dist_smul h ((A.natNeEval2 q).isUnitIffEval U),
      (A.intE3 q h L2Pt.o).2]
  have cross : ∀ w Θ : A.M.F, A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → radius Θ.negShift =
      radius U.negShift →
      A.B.scalarIm q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonomial q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (domDeg.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natNeEval2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valStrictBd h) lab (TransIsLtOne.mapTopBot lab h) norm c₁)
    (cross (h • U) U (fin.valStrictBd h) fin (TransIsLtOne.mapTopBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).negShift * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), L2F.eqNeSimpEq, val3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toGsGeo.sgAbsEq h μ U).symm
  have evalBd := (abs_le.1 (((A.natNeEval2 q).intgIdL T (h • T)).2.2.2.2 ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) L2Pt.o
    ((A.natNeEval2 q).intgIdL _ T).2.1 (A.natNeEval2 q).intEqZero)).1
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3, norm] at evalBd
  have statement_eq_proof_type : (A.natNeEval2 q).b (h • T) ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) =
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (exMatFull (μ • U) T).1, (exMatFull (μ • U) T).2]
  have prod := mul_le_mul ((L2F.distBd2 (L := A.M.Sub Unit) A.mass T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constZeroA
  have := mul_le_mul_of_nonneg_left err (valNN T.negShift)
  rw [mul_smul, boxE μ]
  linarith
end ExplicitInequalitiesCond
set_option maxRecDepth 4096 in
/-- 用归纳法证明DepCondCond_28。 -/
theorem midpointGram : DepCondCond_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelBind⟩ := R.exMatDiagonal
  have all := (gram K dep τ hN hS).all
  have g0A : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  generalize valLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelBind all g0A
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBd
  have hValuePosEq_7 := hN.valPos4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powEq_14]
    ring
  have torsionPoints_2 : 100 * K.tiA 60 ≤ K.lam := (hN.mulBoundAux_6 (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤
      m * (g / √2 ^ l + 2 * K.tiA 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.tiA 29) ^ 2 := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
    have h₃ : 100 ≤ K.tiA 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundAux_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natNeEval2 q).b T (R.mvPEqEval q m) - l * (ε * B + 2 * θ * B * radius T.negShift) ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSmDep.mvPEqEval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0A (root l).1]
      have step := ExplicitInequalitiesCond.mulBoundAux_265 midpoint K.S.bGt.twist (isRelBind l lt.le).1.1
          (isRelBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powBd2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natNeEval2 q).distBd13 T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.tiA 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have pSL := valNN T.negShift
  have j0A : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constZeroA : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤ m *
      ((K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) pSL
    have h₂ := mul_le_mul_of_nonneg_right j0A (show 0 ≤ ε * B + 2 * θ * B * radius T.negShift by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.negShift) =
        m * (2 * K.tiA 2 * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matE5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosEq_6 := hN.valPos4 2
  have fst : K.L * (K.lam + 2 * K.tiA 2) ≤ K.tiA 11 * K.J := by
    have h₁ : K.L * K.lam = K.tiA 13 * K.J := by rw [← RealDep.LamLowDepData.lamEq_3, RealDep.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.tiA 2 = K.tiA 15 * K.J := RealDep.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valPos4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.tiA 2) * radius T.negShift +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matE5 (by positivity)
    _ = K.L * (K.lam + 2 * K.tiA 2) * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powEq_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst pSL) le_rfl
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (saMvP submAux_21)
namespace DepPrimesCond_5
/-- 由线性关系推出对数的上界。 -/
theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diffExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diffExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring
end DepPrimesCond_5
set_option maxRecDepth 4096 in
/-- 逐点验证DepCondCond_17。 -/
theorem varArithLattice : DepCondCond_17 := by
  intro lattice denDom A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 := ((A.natNeEval2 q).intgIdL _ 0).2.1
  have domDeg := K.S.bGt.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := domDeg.box q (R.mvPEqEval q m) y z K.S.ratFuncSubmodule hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := DepPrimesCond_5.logLePow_20 K.S.bGt.nonneg K.S.one_le
    have hmgCore := hK.lamBinEnt
    simp only [SubRead.lamBinEnt] at hmgCore
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hAevalEq_4⟩ := hg
    have hZImpl : submAux_21 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => ResGeo.Renaming.zId2 hAevalEq_4 hdisj.symm (R.dependsOnInl x.1 x.2)
    have edgeAux_6 : saMvP (submAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZImpl]
      have h0 : saMvP (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [saMvP, ResGeo.eventProb]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeAux_6
    have e1 := (domDeg.inv q g (g⁻¹ • R.mvPEqEval q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (domDeg.evalBd q (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) = dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logAux_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.tiA 60 := (hK.valPos4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powEq_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepA : Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
        K.tiA 60 * K.J * radius y.negShift := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.negShift * (m * (3 * K.tiA 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logAux_150
        _ = K.tiA 60 * radius y.negShift * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.tiA 60 * radius y.negShift * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.tiA 60 * K.J * radius y.negShift := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := denDom K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.valNonneg4 hy.1
    simp only [SmMask.logAux_2]
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
/-- 由多项式不等式推出所需的y存在。 -/
private theorem matrixLeAffineHeight (hR : DepCond_3) (hG : DepCond_5) (hK' : StdSubmCond) (arithCond_166 : ArithCond_7)
    (hB : SubmCardCond_5) (hD : FamDistCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauDep K dep τ) (s t : InrD dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.IsFinGenerated y ∧ K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.tiA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.tiA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.tiA 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depAux_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVec4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.GradedFam a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.wittVec4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.tiA 60) (K.tiA 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundAux_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpCore : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.tiA 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithCond_166 K hN a.F (K.mvPIffEval (mat2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLeLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hrpCore
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have relIndexAux_2 : K.tiA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBd]
  have hLamEq_23 : K.tiA 60 * K.lam * K.J ≤ K.tiA 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.lamStrictBd.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SmMask.logAux_2
    linarith
/-- 分情形证明DepCondCond_20。 -/
theorem hKDep : DepCondCond_20 := by
  intro hR hG hK' arithCond_166 hB hD hyAux_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : InrD dep → ℝ≥0, ∃ y : A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.tiA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.tiA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.tiA 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithCond_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyAux_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : InrD dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.tiA 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.tiA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMemL hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMemL, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M05367 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF NumberField
section Count
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义detLogIff。 -/
private def detLogIff (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* WittField P) :=
  B.preimage (fun τ : 𝓞 F →+* WittField P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h
omit [NumberField F] in
/-- 由mem_preimage推出属于detLogIff。 -/
private theorem pairIff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* WittField P} :
    τ ∈ detLogIff B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage
omit [NumberField F] in
/-- 由定义得基数恒等式。 -/
private theorem cardEqFilter (B : Finset (Pair F)) (P : Nat.Primes) :
    (detLogIff B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩
omit [NumberField F] in
/-- 由线性关系推出基数的上界。 -/
private theorem cardLeImage (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← cardEqFilter]
  have diffExp := APF.Ultralimits.PrimesCard2.logBd26 P.2
  calc ((detLogIff B P).card : ℝ) * (1 / 2) ≤ (detLogIff B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)
/-- 改写后证明Arithmetic.intHt恒等式。 -/
private theorem logEq_17 {m : ℤ} (hm : m ≠ 0) : Arithmetic.intHt m = Real.log (m.natAbs : ℝ) := by
  rw [Arithmetic.intHt, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm
/-- 改写后证明幂恒等式。 -/
private theorem powEqMul_7 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : Arithmetic.intHt (m ^ G) = G * Arithmetic.intHt m := by
  rw [logEq_17 (pow_ne_zero G hm), logEq_17 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]
/-- 化简后证明幂恒等式。 -/
private theorem padicInt2 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
/-- 逐点定义primesAux_16。 -/
private def primesAux_16 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩
/-- 逐步推得属于padicValInt。 -/
private theorem padicValIntLeLog {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ Arithmetic.intHt m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [logEq_17 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primesAux_16, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primesAux_16).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
/-- 逐步推得PrimePadicValNatCond。 -/
private theorem padicValIntGt (a : 𝓞 F) (ha : a ≠ 0) :
    PrimePadicValNatCond (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (normFinrank a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ Arithmetic.intHt (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padicValIntLeLog hN s) (Nat.cast_nonneg _)
    _ = normFinrank a := rfl
end Count
section Window
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 由trans_le推出A.dim为正。 -/
private theorem dimPos_2 (A : SmMask) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim
/-- 由多项式不等式推出基数的上界。 -/
private theorem cardLeDim_2 (B : Finset A.prodMes) (w : Nat.Primes → ℝ) {X : ℝ} (hX : PrimePadicValNatCond w X)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := cardLeImage B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dimPos_2 A).le]
/-- 由hB推出S.EvalGtNcard。 -/
private theorem mulLeMulOfNonnegRightDimPos {m m' : ℝ} {q q' : A.prodMes → Prop} (h : S.EvalGtNcard m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.EvalGtNcard m' q' := by
  obtain ⟨B, hB, coeffAux_55⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dimPos_2 A).le),
    fun P hP logHt8 => hq P hP (coeffAux_55 P hP logHt8)⟩
/-- 整理多项式得乘积的上界。 -/
private theorem mulGt_41 {f : A.prodMes → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.BelowA f g)
    (hg : PrimePadicValNatCond g X) (hε : 0 < ε) : S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP logHt8 => not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : PrimePadicValNatCond (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((detLogIff (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (detLogIff (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ detLogIff (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (cardLeDim_2 _ _ hX hw).trans_eq (by ring)
/-- 改写后证明乘积的上界。 -/
private theorem mulGt_58 (pc : NumberFieldPrimesCond) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : PrimePadicValNatCond g X)
    (hε : 0 < ε) :
    S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine mulGt_41 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ sumLeSum ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold SmMask.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)
end Window
/-- 清分母后证明该结论。 -/
theorem monoAnd : HeightTransferCond_16 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => mulLeMulOfNonnegRightDimPos S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      cardAux_4 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      hMulGt := fun hf hg hε => mulGt_41 S hf hg hε
      of_prime := fun hg hε => mulGt_58 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at logHt8
      exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.prodMes, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi =>
      hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold SubRead.card at h1
      rwa [lt_div_iff₀ (dimPos_2 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPW, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPW, hq P hPW logHt8⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP logHt8 => not_not.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dimPos_2 A).ne'
      unfold SmMask.dim
      field_simp
    have hL := padicValIntGt u hu
    exact cardLeDim_2 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := cardEqFilter (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold SmMask.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP logHt8 h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := padicValIntGt M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine mulLeMulOfNonnegRightDimPos S (mulGt_58 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNu : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hpowA : normFinrank (u ^ G) = G * normFinrank u := by
      simp only [normFinrank, map_pow, powEqMul_7 hNu]
      ring
    refine ⟨hpowA, ?_⟩
    have hvAux : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dimPos_2 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hvAux) hd.le).trans hg
    have diffExp : Real.log (P.1 : ℕ) ≤ S.memOfValuationLeOne := (S.hP P hP).2
    have hLogNonneg : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.memOfValuationLeOne :=
      (mul_le_of_le_one_left hLogNonneg hle).trans diffExp
    rw [normFinrankPadicValInt, hpowA, map_pow, padicInt2]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 用外延性验证所需的L存在。 -/
private theorem mulEqMulVec {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : ValFinty φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hvAux : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hvAux]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]
/-- 化简后证明w'恒等式。 -/
private theorem matrixCons_3 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : TopBotCond φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [natDeg, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα
/-- 用外延性验证OrthonormalCond。 -/
private theorem keyCoeff {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittField p)) (N : Matrix 𝒜 𝒜' (WittField p)) (h : OrthonormalCond (M * N)) : OrthonormalCond M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold OrthonormalCond at h ⊢
  rw [key] at h
  exact h.of_comp _
/-- 改写后证明乘积为一。 -/
private theorem oneEq_86 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmapAux := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmapAux
  rw [← hmapAux, h]
  simp
/-- 由L.map构造isLocalFld。 -/
private def isLocalFld (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom
/-- 改写后证明Function.Surjective。 -/
private theorem surjectiveAux_15 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (isLocalFld q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, oneEq_86 h, Matrix.one_mulVec]
/-- 用外延性验证isLocalFld恒等式。 -/
private theorem zModEqMulVec (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    isLocalFld q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 化简后证明isLocalFld恒等式。 -/
private theorem zModEq_122 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : isLocalFld q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 用外延性验证Matrix.of恒等式。 -/
private theorem matrixCast_12 {A : SmMask} (P : A.prodMes) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.psIdl} {w' : σ → 𝒜' → A.psIdl} (h : TopBotCond φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittField P.1) := by
  ext α l'
  simp [Matrix.mul_apply, matrixCons_3 h hL α l', map_sum]
/-- 逐点验证该结论。 -/
theorem arithCont : HeightTransferCond_11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPAux_14, -, -, -, -, -, -, oneInfty2, hZAux, hconstAux, -, -, hPAux_6,
    liftCond_216, -, primesCond_5, -, -, -, -⟩ := Arithmetic.E.arithElimInr
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : APF.Ultralimits.sgEquiv) (x : A.M.F), A.reduceFil P (g • x) = g • A.reduceFil P x :=
    fun g x => SmMask.res5 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (primesCond_5 _ Z E p' p hE hp')
    have h2 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
      simpa using (SmMask.distBd3 P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (S.mvPEqEval w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFil P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [SmMask.resE, hc.matNeZero.smul _ _ _ _ hE.1 hF, RMA.distE]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFil P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFil P ((APF.RMA.box (y) (y')))) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.matNeZero.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := distBd (A.reduceFil P y) (A.reduceFil P y') u v
    linarith [dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (v)))]
  · intro 𝒜' _ _ Z' φ w' g p' hZImpl hoff hpullCore
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullCore.1
    have hW := matrixCast_12 P hpullCore hL
    have hF' : MatrixCond_2 P w' := by
      refine keyCoeff _ (R.map (Int.cast : ℤ → WittField P.1)) ?_
      rw [hW, Matrix.mul_assoc, oneEq_86 indepAux_39, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z' E' (p - p') (eNNRealId φ Z') (isLocalFld _ L) hEImpl (surjectiveAux_15 _ indepAux_39) hq
    have h2 := oneInfty2 _ _ _ _ _ _ h1 (liftCond_216 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hZAux _ _ _ _ h2 (fun α => (hZImpl α).locA g) g⁻¹
    have hZZ : submAux_21 g⁻¹ (submAux_21 g Z) = Z := by
      rw [← hPAux_14, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.reduceFil P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hback : (fun α => ResGeo.moveVar g (ResGeo.moveVar g⁻¹
        (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => isLocalFld _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zModEq_122] using h1.1
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.matNeZero.pull E' L _ a hEImpl.1 hU hF, ← hΦ, ← hback, ← hc.matNeZero.zMod_5 _ _ a g h3.1 hF,
      hred, dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZImpl ⟨E₀, dist12⟩ hoff hpullCore hs
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullCore.1
    have hW := matrixCast_12 P hpullCore hL
    have hF' : MatrixCond_2 P w' := keyCoeff _ (L.map (Int.cast : ℤ → WittField P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z E₀ p (eNNRealId φ Z) (isLocalFld _ L) dist12 (surjectiveAux_15 _ indepAux_39) hq
    have h2 := hZAux _ _ _ _ h1 (fun β => (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β) g
    have h3 := oneInfty2 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zModEq_122] using h1.1
    have hOneBound_24 : dist (A.reduceFil P (g • y))
        (S.ξ P.1 (fun α => ResGeo.moveVar g fun ω => isLocalFld _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.matNeZero.zMod_5 _ _ a g h1.1 hF', hΦ, hc.matNeZero.pull E₀ L _ a dist12.1 hU hF', ← hW, hred,
        dist_smul]
      exact hR E₀ dist12
    have hmodAux := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hEImpl.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hEImpl.2
    have diffExp : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(ResGeo.H fun ω =>
        ResGeo.moveVar g (fun ω => isLocalFld _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.memOfValuationLeOne)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hPAux_6 _ Z' _ E' (p + p') p'' h3 hEImpl hs α
      have h6Aux := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hOneBound_31 := hmodAux.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hOneBound_24 hOneBound_31
      _ = _ := by
        rw [SubRead.binBd]
        ring
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end
