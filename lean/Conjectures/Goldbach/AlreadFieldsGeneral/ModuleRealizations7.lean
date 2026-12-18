import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M69856 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField modularCard
/-- 由整数约束推出基数的上界。 -/
private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring
/-- 由整数约束推出基数的上界。 -/
private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m
/-- 改写后证明和式恒等式。 -/
private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel
/-- 改写后证明和式的上界。 -/
private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
set_option maxHeartbeats 1000000 in
/-- 用归纳法证明该结论。 -/
theorem sizeAux_8 : CardCondHeightTransferCond_2 := by
  intro dualCond_7 cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj
  have hSigma : 100 ≤ L.U := hL.arithAllDegreesFormLe.1
  have hn : 0 < n := hL.arithAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealAux_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hValuationEqBy_3 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (CardCarrier_2 j G.r) ≤ (G.r + 1) ^ n :=
    (cardLePow_22 j G.r).trans hValuationEqBy_3
  have hrUCore_2 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := asIdealAux_4
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrUCore : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUCore_2
  have hnPAux : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [mul_assoc 100]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) h1)
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_125 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_104 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extAux (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have realAux_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have isPreconnected12 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := dualCond_7 L hL G c₀ hF Finset.univ 0 j (by rw [isPreconnected12]; omega) hj
  rw [isPreconnected12] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree
  let mvPIffEval : Unit ⊕ CardCarrier_2 j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective mvPIffEval := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzeroA : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range mvPIffEval →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [mvPIffEval, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have mulLeAdd := ((cardFinset_3 L hL _ _ _ _ _).2 tree).2.2.2.1 mvPIffEval hrows hzeroA
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w2A : Unit ⊕ CardCarrier_2 j G.r → Finset (Fin G.r) → A.psIdl := fun β J => phaseAux G.s (mvPIffEval β).1 J
  let S₀ : ℕ := ∑ I : CardCarrier_2 j G.r, (j - I.1.card)
  have hCard4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardCarrier_2 j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardCarrier_2 j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, mvPIffEval, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hbig : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.U * L.x := by rw [mul_comm L.x]; exact mul_le_mul_of_nonneg_right (by linarith only [hI, hrUCore]) hx0
    unfold smE
    linarith only [h1, h2, hHJ, hJx, realAux_118, hPowEqPowNonneg_5, hPowEqBy_110, hH0, hx0, le_mul_of_one_le_left hx0 extAux]
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 vars w2A
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold natDeg
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hbig I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [hsum2]; linarith only [hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1])
  let fl := G.flag j hj
  let sa8 : Matrix (Unit ⊕ CardCarrier_2 j G.r) (Unit ⊕ CardCarrier_2 j G.r) A.psIdl :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hdetAux : sa8.det = fl.g.det := by
    simp [sa8, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : sa8.det ≠ 0 := by rw [hdetAux]; exact fl.unit.ne_zero
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hDetEq_7 : normFinrank sa8.det ≤ L.J := by
    rw [hdetAux]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : intHt (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [intHt, h]
    simp only [normFinrank, h1, zero_div]
    exact hJ0Aux
  have hSubalgebraDistinct : ∀ β β', sa8 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [sa8] at h
    · simp [sa8] at h
    · have := fl.adapted I I' (by simpa [sa8] using h)
      simp only [Function.comp, mvPIffEval, Sum.elim_inr]
      omega
  have hSubmEq_9 := ((cardFinset_3 L hL _ _ _ _ _).2 hvar).2.2.1 sa8 (fun β => (Nat.sub_le _ _).trans hj)
    hdet0 hDetEq_7 hSubalgebraDistinct hbig (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
  let W := sa8 * Matrix.of w2A
  let zzA : Finset (Fin G.r) → ℝ := smE L.J (G.ℓ + 4 * L.x)
  have hPolyGtAlgebraMap : ∀ J, W (Sum.inl ()) J = phaseAux G.s ∅ J := by
    intro J
    simp [W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, natDeg W (Sum.inl ()) v = valueAux G.s v := by
    intro v
    simp only [natDeg, valueAux, hPolyGtAlgebraMap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, natDeg W (Sum.inr I) v = phaseAux_6 G.s fl.g I v := by
    intro I v
    simp only [natDeg, phaseAux_6, W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ CardCarrier_2 j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (CardCarrier_2 j G.r → ℕ) → Unit ⊕ CardCarrier_2 j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : CardCarrier_2 j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let cardCarrier_3 : (CardCarrier_2 j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let padicAlgCl_3 : (CardCarrier_2 j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : CardCarrier_2 j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hPowEqBy_216 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by simpa only [mul_assoc] using hnPAux : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have hMulEqLeMulOfPosRight_2 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have dist12 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : CardCarrier_2 j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : CardCarrier_2 j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.eNNRealLeMul I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) hValueNonneg_25) hMulBound_27
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (CardCarrier_2 j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have hMulEqBy_51 : ∀ o : CardCarrier_2 j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |cardCarrier_3 o| ≤ L.U * L.J := by
    intro o ho
    have hAevalGtElim : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).2])
    have hQ1Aux : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans hCard4
    have hE := abs_le.1 dist12
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn hJ0Aux
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) hJ0Aux
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hk2Aux : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hMulEqLeMulOfPosRight_2 hJ0Aux
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hPowEqBy_216 hJ0Aux
    have hupAux : cardCarrier_3 o ≤ L.U * L.J / 4 := by simp only [cardCarrier_3]; linarith
    have hlo : -(L.U * L.J / 4) ≤ cardCarrier_3 o := by simp only [cardCarrier_3]; linarith
    have := abs_le.2 ⟨hlo, hupAux⟩
    linarith
  have hFieldEqPow : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sumBound_71 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hq1Aux : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by rw [← mul_assoc 3]; exact Nat.mul_le_mul (by omega) hValuationEqBy_3
  have hq2Aux : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    exact (show 3 ≤ c₀ + 3 by omega).trans (Nat.le_mul_of_pos_right _ this)
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hAddEqBy_85 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) hcnt; ring
    have h6Aux : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have hAddLeFoldl : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.ParTest zzA (fun β : {β // a ≤ rk β} => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) := by
    intro a o hle ho
    refine ⟨?_, hbig, ?_, ?_, hMulEqBy_51 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := hFieldEqPow a o ho
      linarith only [this, hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1]
    · have : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have hstepA : ∀ (a : ℕ) (I : CardCarrier_2 j G.r) (o : CardCarrier_2 j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (cardCarrier_3 (Function.update o I (o I - 1))) (padicAlgCl_3 (Function.update o I (o I - 1))) := by
    intro a I o hIntegrableGt hI0 hlowAux hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.eNNRealLeMul I)
    have hHahnSeriesEq : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have hOneEq_12 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : localHeight (fl.step I) ≤ L.J := by
      have h1 : localHeight (fl.step I) ≤ H := by
        unfold modularCard.localHeight
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp hH0) (fl.finsuppDistinct I).2
      linarith
    have dirAux_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)) ∧
          ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, hvalAux, hform, hAddBound_17, hHformShift⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hLogLeLx : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (hHformShift l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (zzA l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [zzA, smE]
              linarith only [hLogLeLx]
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNeA : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNeA, ↓reduceIte]
          change natDeg W (Sum.inl ()) c = 0
          rw [hWl, hvalAux]
        · change natDeg W (Sum.inr I') c = _
          rw [hWr]
          by_cases hIooEq : I' = I
          · subst hIooEq
            simp [α, hform]
          · have hNeA : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hIooEq this.symm
            simp only [hNeA, ↓reduceIte]
            refine hAddBound_17 I' (lt_of_le_of_ne ?_ fun h => hIooEq (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have hBaseEq_5 := cardFinset_2 L hL hF.base.1 zzA (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (cardCarrier_3 o) (padicAlgCl_3 o)
      (hAddLeFoldl a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hFieldEqPow a o hsum; linarith only [this, hnPAux, hj, hCard4, Nat.le_mul_of_pos_right n hP1]) hI0 (fl.finsuppDistinct I).1 hlh hHahnSeriesEq hOneEq_12 dirAux_11 hS
    have hsh := ((cardFinset_3 L hL _ _ _ _ _).2 hBaseEq_5).2.1
    have hordAux : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hNeA : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeA]
        rfl
      · by_cases hIooEq : I' = I
        · subst hIooEq
          simp [α, ord]
        · have hNeA : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hIooEq this
          rw [Function.update_of_ne hNeA]
          simp [ord, Function.update_of_ne hIooEq]
    rw [hordAux] at hsh
    have hs1 := updateEqSum_2 o I (o I - 1) (fun k _ => k)
    have hs2Core := updateEqSum_2 o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Core
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (CardCarrier_2 j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o)
  have hCutRank : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o hIntegrableGt hI0 ⟨hlowAux, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepA a I o hIntegrableGt hI0 hlowAux hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlowAux I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := updateEqSum_2 o I (o I - 1) (fun k _ => k)
      omega
  have hiterCore : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o hIntegrableGt hk h
      have h1 := hCutRank a I o hIntegrableGt (by omega) h
      have h2 := ih _ hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  let cardAux_144 : CardCarrier_2 j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) x.1 ≤ cardCarrier_3 cardAux_144 := by
    rw [← Fintype.sum_of_injective mvPIffEval hrows
      (fun β => ((j - (mvPIffEval β).1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) (mvPIffEval β).1) _
      (fun x hx => by simp [hzeroA x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (mvPIffEval (Sum.inl u)).1.card : ℕ) : ℝ) *
        smE L.J (G.ℓ + 4 * L.x) (mvPIffEval (Sum.inl u)).1 = j * L.J := by
      simp [mvPIffEval, smE]
    rw [Fintype.sum_sum_type, hinl]
    simp only [cardCarrier_3, E₀, cardAux_144]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [mvPIffEval, Sum.elim_inr, smE]
    rw [Nat.cast_sub hI]
    linarith only [h0]
  have init : Inv 0 cardAux_144 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hSubmEq_9).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hordAux : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord cardAux_144 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [mvPIffEval, ord, cardAux_144]
    rw [hordAux] at h0
    refine ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardAux_144, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterCore a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlowAux, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowAux I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, hlowAux, hle, hsum, hS⟩ := hout M le_rfl
  have hONonneg_2 : ∀ I, o I = 0 := fun I => hlowAux I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact hONonneg_2 I)
  have hPhaseEq_2 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => phaseAux G.s ∅ := by
    funext _ J
    exact hPolyGtAlgebraMap J
  rw [hPhaseEq_2] at hfin
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [cardCarrier_3, hONonneg_2, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M36009 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.toGsGeo.StepGen。 -/
private theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 改写后证明E.exIsFac的上界。 -/
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  have le : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)
/-- 用外延性验证E.H至少为一。 -/
private theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exIsFac v = 0 := by
    ext i j
    simpa [h] using natAbsLeLe E v i j
  simpa [zero] using E.one v
/-- 分情形证明maxAbs的上界。 -/
private theorem univSupLePow_2 (e : ℕ) : maxAbs (RedEmptyLeft.co E.exIsFac E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.exIsFac v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natAbsLeLe E v _ _
  have int : |RedEmptyLeft.co E.exIsFac E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [RedEmptyLeft.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using RedEmptyLeft.coeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int
/-- 由线性关系推出PrimesLogCond_2。 -/
theorem oneBoundOneLePow (comap : MatrixSubCond_3) (lam : DegLamCond) : PrimesLogCond_2 := by
  intro A k E e s hR he
  have hH := oneBd4 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (RedEmptyLeft.co E.exIsFac E.R e) (RedEmptyLeft.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lam20 E) hN (univSupLePow_2 E e)
  rw [lam A E, ← RedEmptyLeft.lam7 E.toData E.cast E.one e, Fintype.card_fin, RedEmptyLeft.cardEqSum2,
    ← BinFm.Data.sumR] at law
  have evalNe := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)))
  have hsRange := RedEmptyLeft.logBd9 (e := e) (R := E.sumR) (H := E.H) (m := E.sumR) (by omega) le_rfl hR hH
  rw [RedEmptyLeft.powLeAdd, Real.log_pow] at hsRange
  push_cast at law hsRange
  rw [Real.log_pow] at law
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M60458 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_22
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixTop {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittField p) {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) :
    OrthonormalCond (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold OrthonormalCond at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this
/-- 按条件分段定义matrixAux_539。 -/
def matrixAux_539 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittField p)
    (w : Matrix σ A (WittField p))
    (S : Finset B) : Matrix σ A (WittField p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0
/-- 用外延性验证matrixAux_539恒等式。 -/
theorem matrixEq_530 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittField p)
    (w : Matrix σ A (WittField p))
    (S : Finset B) : matrixAux_539 top bot t w S =
        matrixAux_83 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixAux_539, matrixAux_83]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixTop_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittField p) {w : Matrix σ A (WittField p)}
    (hw : OrthonormalCond w)
    (S : Finset B) : OrthonormalCond (matrixAux_539 top bot t w S) := by
  rw [matrixEq_530]
  refine matrixTop ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)
/-- 分情形证明matrixAux_539恒等式。 -/
theorem matrixEq_618 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittField p) (w : Matrix σ A (WittField p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixAux_539 top bot t w (insert β S) =
      (matrixAux_539 top bot t w S).updateRow (top β)
        (matrixAux_539 top bot t w S (top β) + ((p : WittField p) ^ 0 * t) • matrixAux_539 top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixAux_539, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]
/-- 用归纳法证明matrixAux_83恒等式。 -/
theorem matrixEq_535 [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmZModCarrier W n}
    {κ : ℝ} {ζ : BotCases W n} (hR : BaseSubmZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
        (top bot : B → σ) (t : WittField p)
    (b : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixAux_539 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixAux_539]
    | insert β S hβ ih =>
      have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [matrixEq_618 hinj t w hβ, hR.mvPDvdEval Z _ b (top β) (bot β) 0 t hNeA hZImpl
          (matrixTop_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixAux_83 top bot t w = matrixAux_539 top bot t w Finset.univ := by
    ext α l
    simp only [matrixAux_83, matrixAux_539]
  rw [hu]
  exact key _
end PrimeNeZeroCond_22
/-- 改写后证明PrimeNeZeroCond_22。 -/
theorem topBot_13 : PrimeNeZeroCond_22 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hZImpl hw hinj hb
  have hsh : ∀ t, ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := fun t =>
    PrimeNeZeroCond_22.matrixEq_535 hR Z w top bot t b hZImpl hw hinj hb
  have hm : topBot_3 κ top bot b = 0 := by
    unfold topBot_3
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨ResGeo.CosDist.sMonEndBd _, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.zId3, hsh]
  · exact Eventually.of_forall fun t => by rw [BinFm.monEnd.zId3, hsh]
  · simp only [hsh, hm, BinFm.monEnd.mat50, BinFm.monEnd.rHEqSupp, BinFm.monEnd.matEqZero9, ENNReal.toReal_zero, sub_zero,
        le_refl]
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_54
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 整理多项式得和式恒等式。 -/
theorem topEq_47 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    topBot_3 κ top bot (a + b) = topBot_3 κ top bot a + topBot_3 κ top bot b := by
  unfold topBot_3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Ultralimits.eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring
/-- 整理多项式得和式恒等式。 -/
theorem mat173 {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittField p)} (hZImpl : LocU (fun ω α => Z α ω))
    (hw : OrthonormalCond w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    cPair (ξ Z w a) (ξ Z w (b₁ + b₂)) = cPair (ξ Z w a) (ξ Z w b₁) + cPair (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring
/-- 沿滤子验证cPair恒等式。 -/
theorem lowE {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittField p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : WittField p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SubmZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁) (h₂ : SubmZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂) :
    cPair c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Ultralimits.cardEqT σ n κ x y * b₂ y := by
  have hlim := (BinFm.monEnd.tendstoGtMat c₁ c₂).comp
    (OnePoint.coe_injective (X := ResGeo.PFC p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZImpl (PrimeNeZeroCond_22.matrixTop hinj _ hw)).symm
end PrimeNeZeroCond_54
/-- 由线性关系推出PrimeNeZeroCond_54。 -/
theorem topBot_14 : PrimeNeZeroCond_54 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZImpl hw hinj hN h₁ h₂
  have hfr : ∀ x, OrthonormalCond (matrixAux_83 top bot x w) :=
      fun x => PrimeNeZeroCond_22.matrixTop hinj x hw
  have hip := PrimeNeZeroCond_54.lowE hR hZImpl hw hinj h₁ h₂
  have prodMulDistribHprod : ∀ t x, c₁.rHBd t = ξ Z (matrixAux_83 top bot x w) b₁ → c₂.rHBd t =
      ξ Z (matrixAux_83 top bot x w) b₂ →
      ((APF.RMA.box (c₁) (c₂))).rHBd t = ξ Z (matrixAux_83 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [BinFm.monEnd.antisymmBdEq2 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZImpl (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hZImpl (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prodMulDistribHprod _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂ using prodMulDistribHprod _ _ e₁ e₂
  · have hptAux : Function.Injective fun v => oneCl (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M,
        BinFm.monEnd.TotalTop (Finset.univ.map ⟨_, hptAux⟩)
          (Function.extend (fun v => oneCl (N v : ZMod p))
            (fun v => ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) fun _ => 0) c =
        ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) - c.rHEqSupp := by
      intro c
      rw [BinFm.monEnd.TotalTop, Finset.sum_map]
      refine congrArg (· - c.rHEqSupp) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => BinFm.monEnd.intSubr _ y c) (hptAux.extend_apply _ (fun _ => 0) v)
    have hsup := BinFm.monEnd.addBd18 (Finset.univ.map ⟨_, hptAux⟩)
      (Function.extend (fun v => oneCl (N v : ZMod p))
        (fun v => ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [PrimeNeZeroCond_54.topEq_47, Finset.sum_congr rfl fun v _ =>
        PrimeNeZeroCond_54.mat173 hR hZImpl (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 按条件分段定义arithAllDegreesForm_10。 -/
def arithAllDegreesForm_10 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0
/-- 逐点定义matrixAux_190。 -/
def matrixAux_190 {A : Type} (t : WittField p) (w : Matrix Bool A (WittField p)) : Matrix Bool A (WittField p) :=
  matrixAux_83 (fun _ : Unit => false) (fun _ => true) t w
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求APF.RMA.box恒等式。 -/
def PrimeNeZeroCond_65 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmZModCarrier W n) (κ : ℝ),
    BaseSubmZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittField p)) (j : Fin n) (N N' s : WittField p), LocU (fun ω α => Z α ω) →
          OrthonormalCond w →
      IsUnit (N - N') →
      (APF.RMA.box (ξ Z (matrixAux_190 N w) (arithAllDegreesForm_4 j)) (ξ Z (matrixAux_190 N' w) (arithAllDegreesForm_4 j))) =
          ξ Z (matrixAux_190 s w) (arithAllDegreesForm_10 j)
/-- 要求幂恒等式。 -/
def PrimeNeZeroCond_76 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmZModCarrier W n) (κ : ℝ),
    BaseSubmZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittField p)) (j : Fin n), LocU (fun ω α => Z α ω) → OrthonormalCond w →
      radius (ξ Z w (arithAllDegreesForm_4 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      cPair (ξ Z w (arithAllDegreesForm_4 j)) (ξ Z w (arithAllDegreesForm_10 j)) = 2 * radius (ξ Z w (arithAllDegreesForm_4 j)) ^ 2 - κ ∧
      cPair (ξ Z w (arithAllDegreesForm_10 j)) (ξ Z w (arithAllDegreesForm_10 j)) + 4 * radius (ξ Z w (arithAllDegreesForm_4 j)) ^ 2 -
        4 * cPair (ξ Z w (arithAllDegreesForm_4 j)) (ξ Z w (arithAllDegreesForm_10 j)) = 2 * κ
/-- 要求距离的上界。 -/
def PrimeNeZeroCond_74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * radius z ^ 2 - κ ≤ cPair h z → dist h V ≤ c * radius z → cPair z V = 2 * radius z ^ 2 - κ →
    cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)
/-- 要求和式的上界。 -/
def PrimeNeZeroCond_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmZModCarrier W n) (κ : ℝ),
    BaseSubmZModBotData ζ ξ κ → SubmZModCond_15 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix Bool A (WittField p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : WittField p),
      LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittField p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * radius (ξ Z (matrixAux_190 s w) (arithAllDegreesForm_4 j)) ^ 2 - κ ≤
        cPair (evalE7 p (fun v => oneCl (N v : ZMod p))
                 (fun v => c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))
          (onePointSubfield_2 s)) (ξ Z (matrixAux_190 s w) (arithAllDegreesForm_4 j))
/-- 要求距离的上界。 -/
def PrimeNeZeroCond_70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : WittField p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1))) ≤ ∑ v : Fin k,
        radius (u v.succ.succ)
/-- 要求PrimeNeZeroCond_50。 -/
def ArithAllDegreesFormCond_69 : Prop := PrimeNeZeroCond_65 → PrimeNeZeroCond_76 → PrimeNeZeroCond_74 → PrimeNeZeroCond_62 → PrimeNeZeroCond_70 →
    PrimeNeZeroCond_50
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_76
variable {n : ℕ}
/-- 以求和定义extIffAux_2。 -/
def extIffAux_2 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT Bool n κ x y * b y
/-- 按条件分段定义extIffAux_3。 -/
def extIffAux_3 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0
/-- 化简后证明和式恒等式。 -/
theorem addEq_592 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ (a + a') b = extIffAux_2 κ a b + extIffAux_2 κ a' b := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
/-- 化简后证明和式恒等式。 -/
theorem addEq_223 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 化简后证明extIffAux_2恒等式。 -/
theorem applyIteNNRealEq (κ : ℝ) (q r : Bool × Fin n) :
    extIffAux_2 κ (extIffAux_3 q) (extIffAux_3 r) = cardEqT Bool n κ q r := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- 逐点验证Fin恒等式。 -/
theorem extIffEq (h : 0 < n) : arithAllDegreesForm_4 (⟨0, h⟩ : Fin n) =
    extIffAux_3 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithAllDegreesForm_4, extIffAux_3, Fin.ext_iff]
/-- 逐点验证和式恒等式。 -/
theorem addEq_575 {k : ℕ} (h : k + 1 < n) :
    arithAllDegreesForm_4 (⟨k + 1, h⟩ : Fin n) = extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithAllDegreesForm_4, extIffAux_3, Fin.ext_iff]
/-- 逐点验证Fin恒等式。 -/
theorem addEq_395 (h : 0 < n) :
    arithAllDegreesForm_10 (⟨0, h⟩ : Fin n) = extIffAux_3 (false, ⟨0, h⟩) + extIffAux_3 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithAllDegreesForm_10, extIffAux_3, Fin.ext_iff]
/-- 逐点验证和式恒等式。 -/
theorem addEq_569 {k : ℕ} (h : k + 1 < n) :
    arithAllDegreesForm_10 (⟨k + 1, h⟩ : Fin n) = (extIffAux_3 (false, ⟨k + 1, h⟩) + extIffAux_3
        (true, ⟨k + 1, h⟩)) +
      (extIffAux_3 (false, ⟨k, by omega⟩) + extIffAux_3 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [arithAllDegreesForm_10, extIffAux_3, Fin.ext_iff]
end PrimeNeZeroCond_76
open PrimeNeZeroCond_76 in
/-- 整理多项式得PrimeNeZeroCond_76。 -/
theorem keyMatrix : PrimeNeZeroCond_76 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZImpl hw
  have key : ∀ a b, cPair (ξ Z w a) (ξ Z w b) = extIffAux_2 κ a b := fun a b => hξ.gram Z w a b hZImpl hw
  rw [← matEqPow, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [extIffEq hj, addEq_395 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [addEq_575 hj, addEq_569 hj]
    simp only [addEq_592, addEq_223, applyIteNNRealEq]
    simp [cardEqT]
    exact ⟨by ring, by ring, by ring⟩
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF RMA
namespace PrimeNeZeroCond_74
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 由多项式不等式推出距离非正。 -/
theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ} (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z)
    (hDistLeMul : dist h V ≤ c * radius z) (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h ((APF.RMA.box (c • z) (V))) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h ((APF.RMA.box (c • z) (V)))
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h ((APF.RMA.box (c • z) (V))) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) (V)))]
/-- 改写后证明距离恒等式。 -/
theorem distEqMul_6 {z V : X} {κ : ℝ} (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf
/-- 改写后证明距离的上界。 -/
theorem distBound_163 (z V : X) (c : ℝ≥0) : dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)
end PrimeNeZeroCond_74
/-- 逐步推得PrimeNeZeroCond_74。 -/
theorem distDistTriangle : PrimeNeZeroCond_74 := by
  intro p _ _ W h z V c κ botAux_2 hDistLeMul hzV hVV
  calc dist h ((c + 2) • z) ≤ dist h ((APF.RMA.box (c • z) (V))) + dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        (add_le_add) (PrimeNeZeroCond_74.distNonpos_2 botAux_2 hDistLeMul hzV) (PrimeNeZeroCond_74.distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, PrimeNeZeroCond_74.distEqMul_6 hVV]
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end

/- P.M93689 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_65
variable {p : ℕ} [Fact p.Prime]
/-- 按条件分段定义matrixAux_559。 -/
def matrixAux_559 {A : Type} (a b c d : WittField p) (w : Matrix Bool A (WittField p)) : Matrix Bool A (WittField p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l
/-- 逐点验证matrixAux_190恒等式。 -/
theorem matrixEq_767 {A : Type} (t : WittField p) (w : Matrix Bool A (WittField p)) :
    matrixAux_190 t w = matrixAux_559 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixAux_190, matrixAux_83, matrixAux_559]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_550 {A : Type} {w : Matrix Bool A (WittField p)} (hw : OrthonormalCond w) {a b c d : WittField p}
    (h : IsUnit (a * d - b * c)) : OrthonormalCond (matrixAux_559 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold OrthonormalCond at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixAux_559, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have k1A := key true
  have k2A := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at k1A k2A
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * k2A - c.coeff 0 * k1A
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * k1A - b.coeff 0 * k2A
    exact (mul_eq_zero.mp e).resolve_right h0
variable {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
/-- 化简后证明M'恒等式。 -/
theorem hMPowZeroEq (hξ : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittField p)}
    (hM : OrthonormalCond M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : WittField p) (hαγ : α ≠ γ)
    (hlev : ∀ m, subMemL (fun i => a (α, i)) m ≤ subMemL (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.mvPDvdEval Z M a α γ 0 χ hαγ hZImpl hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm
/-- 由subst推出M'恒等式。 -/
theorem hMUnitEq (hξ : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M M' : Matrix Bool A (WittField p)}
    (hM : OrthonormalCond M) (a : Bool × Fin n → ℝ≥0) (u : Bool → WittField p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hZImpl hM hu
/-- 分情形证明subMemL的上界。 -/
theorem subMembershipBound_6 (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithAllDegreesForm_4 j (true, i)) m ≤ subMemL (fun i => arithAllDegreesForm_4 j (false, i)) m := by
  have hr : subMemL (fun i => arithAllDegreesForm_4 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold subMemL arithAllDegreesForm_4
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold subMemL arithAllDegreesForm_4
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]
/-- 逐点验证matrixAux_190恒等式。 -/
theorem matrixEq_803 (hξ : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittField p)}
    (hw : OrthonormalCond w) (j : Fin n) {N N' : WittField p} (h : IsUnit (N' - N)) :
    ξ Z (matrixAux_190 N w) (arithAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N 1 N' w) (arithAllDegreesForm_4 j) := by
  set χ : WittField p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hIsUnitEqUnit : IsUnit χ := h.unit⁻¹.isUnit
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 0 1 w) (arithAllDegreesForm_4 j) = ξ Z (matrixAux_559 1 N χ (χ * N') w) (arithAllDegreesForm_4 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _ true false χ
            (by decide)
          (subMembershipBound_6 j) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixAux_559 1 N 1 N' w) (arithAllDegreesForm_4 j) :=
        hMUnitEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl
            (matrixAux_550 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hIsUnitEqUnit])
          (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559]
              ring)
/-- 逐点验证matrixAux_559恒等式。 -/
theorem matrixEq_536 (hξ : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittField p)}
    {N N' : WittField p} (hM : OrthonormalCond (matrixAux_559 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixAux_559 1 N' 1 N w) a = ξ Z (matrixAux_559 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixAux_559 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) hZImpl hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixAux_559 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      matrixAux_559 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixAux_559]
  rw [hsub]
  congr 1
  funext q
  simp
/-- 逐点验证和式恒等式。 -/
theorem addEq_396 (j : Fin n) :
    (arithAllDegreesForm_4 j + fun q => arithAllDegreesForm_4 j (!q.1, q.2)) = arithAllDegreesForm_10 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [arithAllDegreesForm_4, arithAllDegreesForm_10, add_comm]
/-- 逐点验证matrixAux_559恒等式。 -/
theorem matrixEq_679 (hξ : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {w : Matrix Bool A (WittField p)}
    (hw : OrthonormalCond w) (j : Fin n) {N N' : WittField p} (h : IsUnit (N' - N)) (s : WittField p) :
    ξ Z (matrixAux_559 1 N 1 N' w) (arithAllDegreesForm_10 j) = ξ Z (matrixAux_190 s w) (arithAllDegreesForm_10 j) := by
  rw [matrixEq_767]
  calc ξ Z (matrixAux_559 1 N 1 N' w) (arithAllDegreesForm_10 j) = ξ Z (matrixAux_559 1 N 0 (N' - N) w) (arithAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 1 N' w) hξ hZImpl
            (matrixAux_550 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixAux_559 1 N 0 1 w) (arithAllDegreesForm_10 j) :=
        hMUnitEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl (matrixAux_550 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixAux_559]
            · simp [matrixAux_559])
    _ = ξ Z (matrixAux_559 1 s 0 1 w) (arithAllDegreesForm_10 j) :=
        hMPowZeroEq (M := matrixAux_559 1 N 0 1 w) hξ hZImpl
            (matrixAux_550 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixAux_559, Matrix.updateRow_apply]
              ring
            · simp [matrixAux_559, Matrix.updateRow_apply])
end PrimeNeZeroCond_65
open PrimeNeZeroCond_65 in
/-- 整理多项式得PrimeNeZeroCond_65。 -/
theorem isUnitNeg : PrimeNeZeroCond_65 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hZImpl hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : OrthonormalCond (matrixAux_559 1 N 1 N' w) := matrixAux_550 hw (by convert h' using 1; ring)
  rw [matrixEq_803 hξ hZImpl hw j h', matrixEq_803 hξ hZImpl hw j h, matrixEq_536 hξ hZImpl hM,
      ← hξ.add Z _ _ _ hZImpl hM,
    addEq_396, matrixEq_679 hξ hZImpl hw j h' s]
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 改写后证明和式恒等式。 -/
private theorem evalEqCons {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box (a) (b)) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl
/-- 改写后证明距离的上界。 -/
private theorem distBound_164 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]
/-- 逐步推得PrimeNeZeroCond_70。 -/
theorem injectiveZMod_4 : PrimeNeZeroCond_70 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := evalEqCons W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1)))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_69
variable {p : ℕ} [Fact p.Prime] {A : Type}
/-- 化简后证明系数恒等式。 -/
theorem matrixEqCoeff_8 (t : WittField p) (w : Matrix Bool A (WittField p)) (α : Bool) (l : A) :
    (matrixAux_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_297 (t : WittField p) {w : Matrix Bool A (WittField p)} (hw : OrthonormalCond w) :
    OrthonormalCond (matrixAux_190 t w) := by
  unfold OrthonormalCond at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        matrixEqCoeff_8] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_20 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittField p) - (b : WittField p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) =
      algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'
end ArithAllDegreesFormCond_69
open ArithAllDegreesFormCond_69
/-- 整理多项式得该结论。 -/
theorem hunitDist : ArithAllDegreesFormCond_69 := by
  intro sigmaAux_5 fderivAux_19 hclosedAux_3 argumentAux_14 hunitAux_11 p _ _ W n ζ ξ κ _ _ _ _ hSubMemIdeal extAux_5 A _ _ Z w j k N c s hZImpl hw
      hinj hunit
    hc0 hc1 hcle
  show dist (evalE7 p (fun v => oneCl (N v : ZMod p))
      (fun v => c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))
      (onePointSubfield_2 s)) ((∑ v, c v) • ξ Z (matrixAux_190 s w) (arithAllDegreesForm_4 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittField p, OrthonormalCond (matrixAux_190 t w) := fun t => matrixAux_297 t hw
  have sqrtLog_7 : ∀ v, radius (ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j)) =
      radius (ξ Z (matrixAux_190 s w) (arithAllDegreesForm_4 j)) := by
    intro v
    have h1 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 (N v : WittField p) w) j hZImpl (hframe _)).1
    have h2 := (fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)).1
    exact (pow_left_inj₀ (RMA.valNN _) (RMA.valNN _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, contMap⟩ := fderivAux_19 p W n ζ ξ κ hSubMemIdeal Z (matrixAux_190 s w) j hZImpl (hframe s)
  have hNeA : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have pair27 := sigmaAux_5 p W n ζ ξ κ hSubMemIdeal Z w j (N 0) (N 1) s hZImpl hw (isUnitAux_20 hNeA)
  have hspecHineq := hunitAux_11 p W k N (fun v =>
      c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j)) s hinj
  simp only [hc0, hc1, one_smul, pair27, RMA.val3, sqrtLog_7] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  have hPolyMembership := argumentAux_14 p W n ζ ξ κ hSubMemIdeal extAux_5 Z w j (k + 2) N c s hZImpl hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hMinEqCard] at hPolyMembership
  rw [hsum]
  exact hclosedAux_3 p W _ _ _ _ κ hPolyMembership (by exact_mod_cast hspecHineq) g2 contMap
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end

/- P.M63128 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}
/-- 按条件分段定义arithAllDegreesForm_8。 -/
def arithAllDegreesForm_8 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0
/-- 要求所需的c存在。 -/
def SubmZModCond_23 : Prop := PrimeSubfieldCond_2 → FibreTransport.ArithAllDegreesFormCond_9 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmZModCond_4 ξ → BaseSubmZModBotData ζ ξ κ → SubmZModCond_8 ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittField p)) α γ (arithAllDegreesForm_8 α γ j) F c
/-- 要求所需的c存在。 -/
def SubmZModCond_24 : Prop := PrimeSubfieldCond_2 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmZModCond_4 ξ → BaseSubmZModBotData ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittField p)) α γ (arithAllDegreesForm_8 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) (α γ : σ) (j : Fin n) (F : Finset (ResGeo.PFC p)), α ≠ γ →
      LocU (fun ω α => Z α ω) → OrthonormalCond w → ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithAllDegreesForm_8 α γ j) F c
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end

/- P.M04382 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.OmegaMulInvOfUnit
section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 由sgEqX推出sgSub恒等式。 -/
private theorem torEqY_4 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) :
    sgSub (n.tor p D t) • y = y :=
  sgEqX fun a => MatMod.stabA (h a) _
/-- 逐点验证isHomA恒等式。 -/
theorem isHomogeneousEq_4 {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH φ) (D : ℕ)
    (x : WittField p) (y : Ω.F) :
    isHomA h (sgSub (ofFnUnits X.finsuppEqAdd D x) • y) =
        sgSub (ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D x) • isHomA h y := by
  rw [isHomEqSgSub]
  congr 2
  rw [ofFnUnits, ofFnUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits X.finsuppEqAdd D h _ _)
/-- 整理多项式得teichmuller恒等式。 -/
private theorem wittVectorEq_136 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PFC p) - 1) *
      (WittVector.teichmuller p (-1 : PFC p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : WittField p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : PFC p) = 0 := by linear_combination -c
    have vId2 : ((2 : ℕ) : PFC p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (PFC p) p] at vId2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 vId2)
  · exact eq_neg_of_add_eq_zero_left h
/-- 改写后证明teichmuller恒等式。 -/
theorem wittVectorEq_126 (hp : p ≠ 2) (t : PFC p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, wittVectorEq_136 hp, neg_one_mul]
/-- 改写后证明幂恒等式。 -/
theorem powEq_214 (D k : ℕ) (t : PFC p) : subfieldAux_7 (D + k) t ^ p ^ k = subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  rw [subfieldAux_7, subfieldAux_7, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]
/-- 改写后证明幂恒等式。 -/
theorem powEqT (D : ℕ) (t : PFC p) : subfieldAux_7 D t ^ p ^ D = t := by
  rw [subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
/-- 改写后证明和式恒等式。 -/
theorem wittVectorEq_114 (D : ℕ) (t : PFC p) :
    ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) t)) =
            torUnits X.finsuppEqAdd D 1 (subfieldAux_7 D t) := by
  rw [ofFnUnits, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      powEq_214]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torEqOne]
/-- 改写后证明幂恒等式。 -/
theorem zModEqAevalEq (D : ℕ) (τ : PFC p) :
    X.rkEqSm D [((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -τ)] =
      sgSub (torUnits X.finsuppEqAdd D 1 τ) • X.ζ (eval2 (bVec 0)) := by
  rw [SFModules.torEqTor, one_mul, SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
/-- 改写后证明X.rkEqSm恒等式。 -/
theorem subfieldEqTor (D : ℕ) (t : (PFC p)ˣ) :
    X.rkEqSm D [(bVec 1, (t : PFC p))] = sgSub ((X.nlA 0).tor p D t)⁻¹ • X.ζ (eval2 (bVec 0 + bVec 1)) := by
  have hk : (X.nlA 0).DifferentiableIcc (X.nlA 0).up := (X.powBd86 _ _).1
  rw [SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.aevalId2L, torEqY_4 hk, X.aevalId2L, X.zModSubfldEq _ (.inl (Submodule.fg_span_singleton _)), aevalId3L,
      smEqErase]
  congr 3
  simp
/-- 化简后证明WittField。 -/
private theorem powDvdZMod {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : WittField p) ^ k ∣ (x.val : WittField p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : WittField p), ?_⟩
  have e := congrArg (Int.cast : ℤ → WittField p) hc
  push_cast at e
  exact e
/-- 整理多项式得ZMod。 -/
theorem zModRealZMODCond (hp : p ≠ 2) (t : PFC p) :
    (wittVectorTeichmuller [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -t)]).RealZMODCond
      (m + 1) (wittVectorTeichmuller [((bVec 1 : VecPow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have isRelBind : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 isRelBind).isUnit
  intro l
  simp only [wittVectorTeichmuller, mvPolyAux_30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    wittVectorEq_126 hp, neg_mul]
  have d := powDvdZMod (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1 : VecPow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1) : VecPow p m) l) (z := (bVec 1 : VecPow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (bVec 1 : VecPow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring
omit [Fact p.Prime] in
/-- 改写后证明交恒等式。 -/
private theorem aevalEqEqBot_2 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) :
    eval2 u ⊓ eval2 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hvAux, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]
/-- 改写后证明并恒等式。 -/
private theorem eval11 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) :
    X.ζ (eval2 u ⊔ eval2 v) = (APF.RMA.box (X.ζ (eval2 u)) (X.ζ (eval2 v))) := by
  rw [X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    aevalEqEqBot_2 hu hvAux, X.bGt.bot, boxEqTop]
/-- 改写后证明poly2恒等式。 -/
theorem dist55 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    ValNegSingleton.poly2 X a b s = (APF.RMA.box (X.ζ (eval2 (bVec a + s • bVec b))) (X.ζ
        (eval2 ((p : ZMod (p ^ (m + 1))) • bVec b)))) := by
  rw [ValNegSingleton.poly2, primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact eval11 X (i := a) (by simp [h.symm]) (by simp [h.symm])
/-- 改写后证明relIdx恒等式。 -/
private theorem subfieldEqPoly {a b : ℕ} (h : a ≠ b) :
    ValNegSingleton.relIdx X a b ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (ValNegSingleton.poly2 X a b 0) ((ValNegSingleton.mat152 X a b).up)) := by
  obtain ⟨g, h₀, h₁⟩ := rk6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 0
  rw [ValNegSingleton.sr7 h₀ h₁, ValNegSingleton.sr7 h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, boxMidEqL,
    ← ValNegSingleton.matEqSpan2 X h] at fib
  have zero : ptEmb (K := PFC p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PFC p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PFC p)))
  rwa [zero] at fib
/-- 改写后证明wfDvdComap恒等式。 -/
theorem subfieldEqAevalEq : ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _)
    (ValNegSingleton.matPoly2 X zero_ne_one 0)
        ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans (subfieldEqPoly X zero_ne_one))
  rw [e, dist55 X zero_ne_one, zero_smul, add_zero]
omit [Fact p.Prime] in
/-- 改写后证明primrecGtUnpair2恒等式。 -/
private theorem subringEq_17 : (primrecGtUnpair2 0 0 1 1 : sr5 p m) = primrecGtUnpair2 0 1 0 1 := by
  have key : ∀ a b : ℕ, (primrecGtUnpair2 0 a b 1 : sr5 p m) ≤ primrecGtUnpair2 0 b a 1 := fun a b => by
    simp only [primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one]
    have e : (bVec a + bVec b : VecPow p m) = bVec b + bVec a := add_comm _ _
    have hm : (p • bVec b : VecPow p m) = p • (bVec b + bVec a) + -(p • bVec a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)
/-- 改写后证明poly2恒等式。 -/
private theorem equiv9 : ValNegSingleton.poly2 X 0 1 1 = ValNegSingleton.poly2 X 1 0 1 := by
  rw [ValNegSingleton.poly2, ValNegSingleton.poly2, subringEq_17]
/-- 用外延性验证relIdx恒等式。 -/
private theorem subfieldEq_23 : ValNegSingleton.relIdx X 0 1 ∞ =
    ValNegSingleton.relIdx X 1 0 ((0 : PFC p) : OnePoint (PFC p)) := by
  classical
  let γ : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PFC p) : OnePoint (PFC p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PFC p) : OnePoint (PFC p)) = (1 : PFC p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (PFC p)) = (0 : PFC p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (oneMod3 p).image (γ • ·) = oneMod3 p := by
    simp only [oneMod3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [ValNegSingleton.relIdx, ValNegSingleton.relIdx, ValNegSingleton.elimBdMem, ValNegSingleton.elimBdMem,
    ← imE p _ (oneMod8 _ _ _) ∞ γ, nodes, e]
  refine rangeOnePtEq p _ _ _ _ (ValNegSingleton.sfIff4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, ValNegSingleton.oneEqC, ValNegSingleton.sfEqA]
  · rw [inv_smul_eq_iff.2 e₁.symm, ValNegSingleton.sfEqB, ValNegSingleton.sfEqB, equiv9]
  · rw [inv_smul_eq_iff.2 e₀.symm, ValNegSingleton.sfEqA, ValNegSingleton.oneEqC]
/-- 改写后证明wfDvdComap恒等式。 -/
theorem aevalEqEq_35 : ValNegSingleton.wfDvdComap X 0 1 ∞ =
    (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))) := by
  have hvAux : ValNegSingleton.mat152 X 1 0 = ValNegSingleton.mat152 X 0 1 := by
    simp only [ValNegSingleton.mat152, ValNegSingleton.submatEqMul, add_comm]
  have keep := ValNegSingleton.matPoly2 X one_ne_zero 0
  have equivPerm := subfieldEqPoly X one_ne_zero
  rw [hvAux] at keep equivPerm
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _) keep
    ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans ((subfieldEq_23 X).trans equivPerm))
  rw [e, dist55 X one_ne_zero, zero_smul, add_zero]
/-- 改写后证明sgSub恒等式。 -/
private theorem torEqY_3 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) :
    sgSub (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torEqY_4 h]
/-- 改写后证明AtTopCond_2。 -/
theorem wittVectorGt_4 (hp : p ≠ 2) (hX : SubmSubfieldSubfieldCond_2 X) (t : (PFC p)ˣ) :
    AtTopCond_2 p (fun D => (APF.RMA.box (sgSub (ofFnUnits X.finsuppEqAdd D
        (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) •
        X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))))
            (ValNegSingleton.wfDvdComap X 0 1 (t : PFC p)) := by
  have hKLePow : (X.nlA 0).DifferentiableIcc (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) := by
    rw [← X.mvP33]
    exact X.mvP196 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))] [((bVec 1 : VecPow p m), (t : PFC p))] (by simp)
        (by simp)
    (zModRealZMODCond hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have opTgt := sfTor (ValNegSingleton.valEqZero306 X 0) (ValNegSingleton.poly27 X zero_ne_one) D
      (adjoinRoot D t)
  have e : ((adjoinRoot D t : (PFC p)ˣ) : PFC p) = subfieldAux_7 D t := rfl
  have hR : sgSub ((X.nlA 0).tor p D (adjoinRoot D t))⁻¹ • ValNegSingleton.poly2 X 0 1 1 =
      (APF.RMA.box (X.rkEqSm D [((bVec 1 : VecPow p m), ((adjoinRoot D t : (PFC p)ˣ) : PFC p))]) (X.ζ
          (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
    rw [dist55 X zero_ne_one, one_smul, sg17.boxE, torEqY_3 hKLePow, subfieldEqTor]
  rw [e, powEqT, hR] at opTgt
  have hw : X.rkEqSm D (submSubfieldSubfield D [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))]) =
      sgSub (ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) • X.ζ
          (eval2 (bVec 0)) := by
    rw [wittVectorEq_114, ← zModEqAevalEq]
    simp [submSubfieldSubfield, subfieldAux_7]
  rw [hw] at hD
  have key := (hD.box (SuccH.reflA (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) le_rfl)).trans
      opTgt.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]
end Omega
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.OmegaMulInvOfUnit
end
end
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.OmegaSpanSingletonSmulEq
section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 由sm34构造evalEqMap。 -/
abbrev evalEqMap : ResGeo.MonotoneZero p Ω :=
  sm34 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)
/-- 由smId2推出evalEqMap恒等式。 -/
theorem star7 (s : OnePoint (PFC p)) : (evalEqMap X).rHBd s = ValNegSingleton.wfDvdComap X 0 1 s := smId2 p _ _ s
/-- 化简后证明基数恒等式。 -/
private theorem cardEq_85 : (oneMod3 p).card = 3 := by
  classical
  simp [oneMod3]
/-- 化简后证明属于oneMod3。 -/
private theorem sumEqInc (f : OnePoint (PFC p) → ℝ) :
    ∑ v ∈ oneMod3 p, f v = f ((0 : PFC p) : OnePoint (PFC p)) + f
        ((1 : PFC p) : OnePoint (PFC p)) + f ∞ := by
  classical
  simp [oneMod3, Finset.sum_insert, add_assoc]
/-- 改写后证明幂的上界。 -/
theorem powLeSubfield (t : PFC p) (ht0Aux : t ≠ 0) (ht1Aux : t ≠ 1) :
    radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have hs : ((t : PFC p) : OnePoint (PFC p)) ∉ oneMod3 p := by simp [oneMod3, ht0Aux, ht1Aux]
  have := matBd19 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)
      (by rw [cardEq_85]; norm_num)
    hs 1 (by rw [cardEq_85]; norm_num) one_ne_zero (evalEqMap X)
  rw [matEqPow, NNReal.coe_one, div_one, inv_one, one_smul, ← smId2] at this
  exact this
/-- 改写后证明和式恒等式。 -/
private theorem subfieldEqPow :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up + (evalEqMap X).intSubr
        ((1 : PFC p) : OnePoint (PFC p))
        (ValNegSingleton.poly2 X 0 1 1) + (evalEqMap X).intSubr ∞ (X.nlA 0).degEv - (evalEqMap X).rHEqSupp =
            radius (evalEqMap X) ^ 2 := by
  have H := (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).eq
  rw [BinFm.monEnd.TotalTop, sumEqInc, ValNegSingleton.sfEqA, ValNegSingleton.sfEqB,
      ValNegSingleton.oneEqC] at H
  exact H
/-- 改写后证明evalEqMap的上界。 -/
private theorem subfieldLePow :
    (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1) ≤ radius (evalEqMap X) ^ 2 := by
  have h := BinFm.monEnd.matBd3 (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1)
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) = ValNegSingleton.poly2 X 0 1 1 := by
    rw [star7]; exact ValNegSingleton.poly27 X zero_ne_one
  have n := BinFm.monEnd.matMatEq (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p))
  rw [fib] at h n
  rwa [matEqPow, n] at h
/-- 由线性关系推出evalEqMap的上界。 -/
theorem supportMonomialMatrixBoundLe (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) : (evalEqMap X).rHEqSupp ≤ κ := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  linarith [subfieldLePow X]
/-- 由线性关系推出evalEqMap的上界。 -/
theorem finPolyLe (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    κ ≤ (evalEqMap X).rHEqSupp := by
  obtain ⟨a, b, hab, ha0, ha1Core, hb0Aux, hb1, hk⟩ := hgen
  have fin : (evalEqMap X).MatEnd :=
    (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin
  rw [← star7, ← star7] at hk
  have mat26 := addLeMat p (a := ((a : PFC p) : OnePoint (PFC p))) (b := ((b : PFC p) : OnePoint (PFC p)))
    (by simpa using hab) ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)) fin
  have caA := powLeSubfield X a ha0 ha1Core
  have cbA := powLeSubfield X b hb0Aux hb1
  have box := BinFm.monEnd.addBd8 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p)) 0
    ((APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))))
  rw [BinFm.monEnd.valEqZero29, zero_add, boxMidEqL 0, boxEqTop] at box
  have hSupportMonomialEq_12 := BinFm.monEnd.matBd3 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p))
    ((APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))))
  have self := ZeroSpace.mat31 ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))
  have casesZero : radius ((evalEqMap X).rHBd (a : PFC p)) = radius (evalEqMap X) := BinFm.monEnd.matMatEq _ _
  have c1 := matE (evalEqMap X) (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (PFC p) p)
    ((APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))))
  have c2 := matE ((APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))))
      ((evalEqMap X).rHBd (a : PFC p))
  have hDivNeZeroDistinct_4 : radius ((evalEqMap X).rHBd (a : PFC p)) ^ 2 = radius (evalEqMap X) ^ 2 := by rw [casesZero]
  linarith
/-- 由线性关系推出幂的上界。 -/
theorem powLeSubfield_2 (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) (torsionPoints : κ ≤ (evalEqMap X).rHEqSupp) :
    radius (evalEqMap X) ^ 2 ≤
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p))
          ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  rw [star7, ValNegSingleton.poly27 X zero_ne_one]
  linarith
open Classical in
/-- 由mkOfDetNeZero构造matGroup。 -/
private def matGroup : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)
open Classical in
/-- 化简后证明matGroup恒等式。 -/
private theorem oneEqMod2 (t : PFC p) : (matGroup : GL (Fin 2) (PFC p)) • ((t : PFC p) : OnePoint (PFC p)) =
    ((1 - t : PFC p) : OnePoint (PFC p)) := by
  simp [matGroup, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
open Classical in
/-- 化简后证明matGroup恒等式。 -/
private theorem onePtEqMod : (matGroup : GL (Fin 2) (PFC p)) • (∞ : OnePoint (PFC p)) = ∞ := by
  simp [matGroup, OnePoint.smul_infty_eq_ite]
open Classical in
/-- 用归纳法证明evalEqMap恒等式。 -/
private theorem algebraMapEqAct
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) :
    (evalEqMap X).algMap7 matGroup =
      (evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1))
          (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit) := by
  refine BinFm.monEnd.sMonStepEq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [BinFm.monEnd.algEqAdd, onePtEqMod, BinFm.monEnd.app5, star7]; exact hinf.symm
  | coe t =>
    rw [BinFm.monEnd.algEqAdd, oneEqMod2, BinFm.monEnd.app5, star7, star7]
    exact (ValNegSingleton.sub77 X zero_ne_one t).symm
open Classical in
/-- 改写后证明evalEqMap恒等式。 -/
private theorem subfieldEq_33
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) =
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p))
          ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := algebraMapEqAct X hinf
  have pairEq : (matGroup (p := p)) • ((0 : PFC p) : OnePoint (PFC p)) = ((1 : PFC p) : OnePoint (PFC p)) := by
    rw [oneEqMod2, sub_zero]
  have ms := (BinFm.monEnd.matE137 (evalEqMap X) (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p))
    ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) (matGroup (p := p))).2.2
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) =
      FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) := by
    rw [← BinFm.monEnd.app5, ← e, BinFm.monEnd.algEqAdd, pairEq]
  rw [pairEq, e] at ms
  have key : BinFm.monEnd.intSubr ((0 : PFC p) : OnePoint (PFC p))
      (FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))))
      ((evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1))
          (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)) =
      (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) :=
    BinFm.monEnd.monotoneZeroLeOneEq _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms
omit [Fact p.Prime] in
/-- 化简后证明交恒等式。 -/
private theorem aevalEqEqBot_3 : eval2 (bVec 1 : VecPow p m) ⊓ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : VecPow p m => v 1) hd
  simp at h1
  simp [← h1]
omit [Fact p.Prime] in
/-- 改写后证明交恒等式。 -/
private theorem aevalEqEqBot_4 : eval2 (bVec 1 : VecPow p m) ⊓ eval2
    ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : VecPow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]
omit [Fact p.Prime] in
/-- 改写后证明并恒等式。 -/
private theorem aevalEqEq_72 : eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) =
    eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • bVec 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • bVec 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • bVec 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩
/-- 改写后证明X.a恒等式。 -/
theorem submSubfieldInlEq
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ
        (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0))))) :
    X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞ := by
  have fg := fun v : VecPow p m => (Or.inl (Submodule.fg_span_singleton v) : ModulesH (eval2 v))
  rw [hinf, sg17.boxE, X.zModSubfldEq _ (fg _), X.zModSubfldEq _ (fg _), aevalId3L, aevalId3L, map_smul,
    ValNegSingleton.sgEqSF2 zero_ne_one, ValNegSingleton.sgEqSF zero_ne_one]
  have neg : eval2 (-bVec 1 : VecPow p m) = eval2 (bVec 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (bVec 1 : VecPow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.bGt.mod _ _ (fg _) (fg _), X.bGt.mod _ _ (fg _) (fg _), aevalEqEqBot_3, aevalEqEqBot_4,
      aevalEqEq_72]
/-- 分情形证明evalEqMap等条件同时成立。 -/
theorem subfieldBound
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))))
    (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    (evalEqMap X).MatEnd ∧ (evalEqMap X).rHEqSupp ≤ κ ∧
      ∀ t : PFC p, radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have torsionPoints := finPolyLe X hgen
  refine ⟨(sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin,
    supportMonomialMatrixBoundLe X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [subfieldEq_33 X (submSubfieldInlEq X hinf)]
    exact powLeSubfield_2 X hsum torsionPoints
  by_cases h1 : t = 1
  · subst h1
    exact powLeSubfield_2 X hsum torsionPoints
  exact powLeSubfield X t h0 h1
end Omega
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.OmegaSpanSingletonSmulEq
end
end
end

/- P.M04245 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.AndCongrRightIffToNatFalse
section truncSum
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
/-- 按条件分段定义submZMod_81。 -/
def submZMod_81 : Unit × Bool → MSS → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α
variable {Z α γ j}
omit [Fact p.Prime] in
/-- 逐点验证LocU。 -/
theorem submZModGt_10 (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    LocU (fun ω x => submZMod_81 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hZImpl.comp (cardEqSubtype f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, submZMod_81]
omit [NeZero p] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_409 (h : α ≠ γ) (z : WittField p) :
    OrthonormalCond (matrixAux_163 α γ z (1 : Matrix A A (WittField p))) := by
  have e : (fun a l => ((matrixAux_163 α γ z (1 : Matrix A A (WittField p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixAux_163, matrixAux_83, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold OrthonormalCond
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by change (Matrix.transvection α γ (z.coeff 0)).det ≠ 0; rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)
/-- 按条件分段定义arithAllDegreesForm_47。 -/
def arithAllDegreesForm_47 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0
omit [NeZero p] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_136 : OrthonormalCond (1 : Matrix A A (WittField p)) := by
  have e : (fun a l => ((1 : Matrix A A (WittField p)) a l).coeff 0) = (1 : Matrix A A (PFC p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold OrthonormalCond
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)
omit [NeZero p] in
/-- 改写后证明OrthonormalCond。 -/
theorem linearIndependentUniqueIff (z : WittField p) : OrthonormalCond (matrixAux_177 () z) := by
  unfold OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixAux_177] at this
omit [Fintype A] in
/-- 分情形证明和式恒等式。 -/
theorem singleEq_80 : arithAllDegreesForm_8 α γ j = Pi.single (α, j) 1 + arithAllDegreesForm_47 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [arithAllDegreesForm_8, arithAllDegreesForm_47, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]
/-- 分情形证明matrixAux_163恒等式。 -/
theorem submZModEq_13 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittField p) :
    ξ Z (matrixAux_163 α γ z 1) (arithAllDegreesForm_8 α γ j) =
      (APF.RMA.box (ξ (submZMod_81 Z α γ) (matrixAux_177 () z) (Pi.single ((), j) 1)) (ξ Z 1 (arithAllDegreesForm_47 γ j))) := by
  have hw := matrixAux_409 h z
  rw [singleEq_80, fr.add _ _ _ _ hZImpl hw]
  let hInjectiveEq_3 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let rootChainTop : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hConstantCoeffApply_2 : ∀ u, hInjectiveEq_3 u = α := fun _ => rfl
  have hMemFilterEq_8 : ∀ u, rootChainTop u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixAux_163 α γ z 1) hInjectiveEq_3 (Pi.single (α, j) 1) hZImpl hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixAux_163 α γ z 1) rootChainTop (arithAllDegreesForm_47 γ j) hZImpl hw fun q hq => by
    simp only [arithAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have s3A := fr.sub Z 1 rootChainTop (arithAllDegreesForm_47 γ j) hZImpl matrixAux_136 fun q hq => by
    simp only [arithAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : submZMod_81 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, submZMod_81]
  have pl := fr.pull Z L (matrixAux_177 () z) (Pi.single ((), j) 1) hZImpl (by
    convert submZModGt_10 hZImpl h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (linearIndependentUniqueIff z)
  rw [← hL] at pl
  rw [s1, s2, s3A, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hConstantCoeffApply_2, matrixAux_163, matrixAux_83, matrixAux_177, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hConstantCoeffApply_2, Pi.single_apply]
  · congr 1
    funext u l
    simp [hMemFilterEq_8, matrixAux_163, matrixAux_83, Matrix.one_apply, h]
omit [Fintype A] in
/-- 分情形证明和式的上界。 -/
theorem subMembershipBound_10 (h : α ≠ γ) (m : ℕ) :
    Ultralimits.subMemL (fun i => arithAllDegreesForm_8 α γ j (α, i)) (m + 1) ≤
        Ultralimits.subMemL (fun i => arithAllDegreesForm_8 α γ j (γ, i)) m := by
  have hα : ∀ i, arithAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithAllDegreesForm_8, h]
  have hγ : ∀ i, arithAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithAllDegreesForm_8, Ne.symm h]
  unfold Ultralimits.subMemL
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]
/-- 分情形证明matrixAux_163恒等式。 -/
theorem wittVectorEq_47 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittField p) :
    ξ Z (matrixAux_163 α γ z 1) (arithAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (arithAllDegreesForm_8 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hkerAux : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PFC p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hkerAux
  obtain ⟨χ, hχ⟩ := hkerAux
  have e : matrixAux_163 α γ z (1 : Matrix A A (WittField p)) =
      (matrixAux_163 α γ t (1 : Matrix A A (WittField p))).updateRow α
      (matrixAux_163 α γ t (1 : Matrix A A (WittField p)) α +
          ((p : WittField p) ^ 1 * χ) • matrixAux_163 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixAux_163, matrixAux_83, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : WittField p) * χ := by linear_combination (-1 : WittField p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixAux_163, matrixAux_83, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.mvPDvdEval Z _ _ α γ 1 χ h hZImpl (matrixAux_409 h t) (subMembershipBound_10 h)]
/-- 逐点验证Unit恒等式。 -/
theorem single23 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : LocU (fun ω (_ : Unit) => Z a ω) :=
    hZImpl.comp (cardEqSubtype (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have constantCoeffEqAdd := fr.sub Z 1 ia (Pi.single (a, i) 1) hZImpl matrixAux_136 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hZImpl (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrixAux_136
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, constantCoeffEqAdd]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]
/-- 取arithAllDegreesForm_57为arithAllDegreesForm_8 γ α j。 -/
def arithAllDegreesForm_57 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := arithAllDegreesForm_8 γ α j
omit [Fintype A] in
/-- 逐点验证两项为零。 -/
theorem valueEqZero_788 (a : A) (hj : (j : ℕ) = 0) : arithAllDegreesForm_47 a j = 0 := by
  funext x
  simp [arithAllDegreesForm_47, hj]
omit [Fintype A] in
/-- 逐点验证Pi.single恒等式。 -/
theorem singleEq_74 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    arithAllDegreesForm_47 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [arithAllDegreesForm_47, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega
/-- 由fr.smul推出Fin为零。 -/
theorem valueEqZero_726 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hZImpl matrixAux_136
  rwa [zero_smul, RMA.valEqZero3] at this
/-- 以求和定义arithAllDegreesForm_53。 -/
def arithAllDegreesForm_53 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * cardEqT A n κ x y * b y
/-- 化简后证明和式恒等式。 -/
theorem addEq_510 (a a' c : A × Fin n → ℝ≥0) : arithAllDegreesForm_53 κ (a + a') c =
    arithAllDegreesForm_53 κ a c + arithAllDegreesForm_53 κ a' c := by
  simp only [arithAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
/-- 化简后证明和式恒等式。 -/
theorem addEq_478 (a c c' : A × Fin n → ℝ≥0) : arithAllDegreesForm_53 κ a (c + c') =
    arithAllDegreesForm_53 κ a c + arithAllDegreesForm_53 κ a c' := by
  simp only [arithAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 化简后证明两项为零。 -/
theorem valueEqZero_717 (c : A × Fin n → ℝ≥0) : arithAllDegreesForm_53 κ 0 c = 0 := by simp [arithAllDegreesForm_53]
/-- 化简后证明两项为零。 -/
theorem valueEqZero_531 (a : A × Fin n → ℝ≥0) : arithAllDegreesForm_53 κ a 0 = 0 := by simp [arithAllDegreesForm_53]
/-- 化简后证明Pi.single恒等式。 -/
theorem singleEq_100 (x y : A × Fin n) : arithAllDegreesForm_53 κ (Pi.single x 1) (Pi.single y 1) =
    cardEqT A n κ x y := by
  simp only [arithAllDegreesForm_53, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- 分情形证明cPair恒等式。 -/
theorem matrixEq_266 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithAllDegreesForm_8 α γ j)) = ((j : ℕ) + 1) * κ ∧
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithAllDegreesForm_57 α γ j)) = (j : ℕ) * κ ∧
    radius (ξ Z 1 (arithAllDegreesForm_8 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← matEqPow, fr.gram _ _ _ _ hZImpl matrixAux_136, fr.gram _ _ _ _ hZImpl matrixAux_136,
      fr.gram _ _ _ _ hZImpl matrixAux_136]
  change arithAllDegreesForm_53 κ _ _ = _ ∧ arithAllDegreesForm_53 κ _ _ = _ ∧ arithAllDegreesForm_53 κ _ _ = _
  rw [arithAllDegreesForm_57, singleEq_80, singleEq_80]
  simp only [addEq_510, addEq_478, singleEq_100]
  by_cases hj : (j : ℕ) = 0
  · simp only [valueEqZero_788 _ hj, valueEqZero_717, valueEqZero_531, cardEqT, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [singleEq_74 _ hk, singleEq_100, cardEqT, hk]
    simp [h, Ne.symm h]
    ring
/-- 按条件分段定义matrixAux_560。 -/
def matrixAux_560 (α γ : A) : Matrix Bool A (WittField p) :=
  fun b l => (1 : Matrix A A (WittField p)) (if b then γ else α) l
/-- 按条件分段定义simpAllAux。 -/
def simpAllAux (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩
omit [Fintype A] [DecidableEq A] in
/-- 由定义得simpAllAux恒等式。 -/
theorem simpAllEq (h : α ≠ γ) (b : Bool) : simpAllAux h b = if b then γ else α := rfl
omit [NeZero p] [Fintype A] in
/-- 逐点验证matrixAux_190恒等式。 -/
theorem matrixEq_737 (h : α ≠ γ) (z : WittField p) :
    matrixAux_190 z (matrixAux_560 α γ) = (matrixAux_163 α γ z (1 : Matrix A A (WittField p))).submatrix
        (simpAllAux h) id := by
  funext b l
  cases b <;> simp [matrixAux_190, matrixAux_163, matrixAux_83, matrixAux_560, simpAllEq, Matrix.one_apply, h]
omit [NeZero p] in
/-- 改写后证明OrthonormalCond。 -/
theorem matrixAux_297 (h : α ≠ γ) (z : WittField p) : OrthonormalCond (matrixAux_190 z (matrixAux_560 α γ)) := by
  rw [matrixEq_737 h]
  exact (matrixAux_409 h z).comp _ (simpAllAux h).injective
/-- 逐点验证matrixAux_163恒等式。 -/
theorem matrixEq_616 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : WittField p) :
    ξ Z (matrixAux_163 α γ z 1) (arithAllDegreesForm_8 α γ j) =
        ξ Z (matrixAux_190 z (matrixAux_560 α γ)) (arithAllDegreesForm_4 j) := by
  rw [fr.sub Z _ (simpAllAux h) _ hZImpl (matrixAux_409 h z) fun q hq => ?_, matrixEq_737 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [arithAllDegreesForm_8, arithAllDegreesForm_4, simpAllEq, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [simpAllEq, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [simpAllEq, e]⟩
    simp [arithAllDegreesForm_8, hα, hγ]
/-- 由线性关系推出cPair恒等式。 -/
theorem matrixEqMul_33 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) {a b : PFC p}
    (hab : a ≠ b) :
    cPair (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p a) 1) (arithAllDegreesForm_8 α γ j))
      (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p b) 1) (arithAllDegreesForm_8 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [matrixEq_616 fr hZImpl h, matrixEq_616 fr hZImpl h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : OrthonormalCond (matrixAux_560 α γ : Matrix Bool A (WittField p)) :=
      matrixAux_136.comp _ (simpAllAux h).injective
  have P := isUnitNeg p W n ζ ξ κ fr Z (matrixAux_560 α γ) j ta tb ta hZImpl hw hu
  obtain ⟨G₁, G₂, -⟩ := keyMatrix p W n ζ ξ κ fr Z (matrixAux_190 ta (matrixAux_560 α γ)) j hZImpl
      (matrixAux_297 h ta)
  have box := ZeroSpace.mat31 (ξ Z (matrixAux_190 ta (matrixAux_560 α γ)) (arithAllDegreesForm_4 j))
    (ξ Z (matrixAux_190 tb (matrixAux_560 α γ)) (arithAllDegreesForm_4 j))
  rw [P, G₂, G₁] at box
  linarith
omit [Fintype A] in
/-- 分情形证明差恒等式。 -/
theorem subEq_57 (h : α ≠ γ) :
    eNNRealLeMetric n κ (fun i => arithAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ
        (fun i => arithAllDegreesForm_8 α γ j (γ, i)) = κ := by
  have hα : ∀ i, arithAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [arithAllDegreesForm_8, h]
  have hγ : ∀ i, arithAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithAllDegreesForm_8, Ne.symm h]
  simp only [Ultralimits.eNNRealLeMetric, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hNeA : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hNeA]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring
variable (b : SmModules ζ κ (fun _ : Unit => (j : ℕ)) (submZMod_81 Z α γ))
/-- 分情形证明幂恒等式。 -/
theorem isHomogeneousEqSide (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (side : Bool) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec side.toNat))) =
      ξ Z 1 (arithAllDegreesForm_47 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, zero_smul, show eval2 (0 : VecPow p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).bGt.bot, valueEqZero_788 _ hj,
      valueEqZero_726 fr hZImpl]
    exact FMS.coneEqZero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hknAux : k < n := by omega
    have hln : ∀ a : VecPow p (j : ℕ), eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        isHomMap a ((⟨k, hknAux⟩ : Fin n) + 1) := by
      intro a
      simp only [PPM.isHomMap, eval2]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, singleEq_74 _ hk]
    cases side
    · have e := b.zMod_27 () 0 ⟨k, hknAux⟩ (by simp; omega)
      simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
      refine e.trans ?_
      exact single23 fr hZImpl α _
    · have e := b.pairA () ⟨k, hknAux⟩ (by simp; omega)
      refine e.trans ?_
      exact single23 fr hZImpl γ _
/-- 由fr推出幂恒等式。 -/
theorem isHomogeneousEq_5 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1))) =
        ξ Z 1 (arithAllDegreesForm_47 γ j) :=
  isHomogeneousEqSide b fr hZImpl true
/-- 改写后证明isHomA恒等式。 -/
theorem isHomogeneousEqSingle (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 (bVec 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zMod_27 () 0 j le_rfl
  simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
  have hln : eval2 (bVec 0 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 0) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln]
  exact e.trans (single23 fr hZImpl α j)
/-- 改写后证明幂恒等式。 -/
theorem isHomogeneousEq_6 (fr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((APF.RMA.box ((b.X ()).ζ (eval2 (bVec 1))) ((b.X ()).ζ
        (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 0))))) =
      ξ Z 1 (arithAllDegreesForm_57 α γ j) := by
  rw [isHomA, FMS.coneE]
  have e := b.pairA () j le_rfl
  have hln : eval2 (bVec 1 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 1) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln, e, show ζ (fun _ : Unit => submZMod_81 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from single23 fr hZImpl γ j]
  have low := isHomogeneousEqSide b fr hZImpl false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [isHomA] at low
  rw [low, arithAllDegreesForm_57, singleEq_80, fr.add _ _ _ _ hZImpl matrixAux_136]
end truncSum
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.AndCongrRightIffToNatFalse
end
end

/- P.M01848 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open Classical in
/-- 要求top。 -/
def PrimeNeZeroCond_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittField p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → Function.Injective (Sum.elim top bot) →
    (∀ β', SubMem (fun i => a (top β', i)) fun i => a (bot β', i)) →
    IsUnitRelativeInequalityAtCond ξ κ Z w (top β) (bot β) (arithAllDegreesForm_8 (top β) (bot β) j)
      (insert ((s.coeff 0 : ResGeo.PFC p)) (Finset.univ.image fun v => ((N v : WittField p).coeff 0 : ResGeo.PFC p))) c →
    SubmZModMatrixBotData ξ κ Z w top bot N s a (θ • arithAllDegreesForm_8 (top β) (bot β) j) (θ • c)
/-- 要求PrimeNeZeroCond_28。 -/
def ArithAllDegreesFormCond_67 : Prop := PrimeNeZeroCond_36 → PrimeNeZeroCond_44 → PrimeNeZeroCond_54 → PrimeNeZeroCond_22 → PrimeNeZeroCond_69 →
  SubmZModCond_23 → SubmZModCond_24 → FibreTransport.ArithAllDegreesFormCond_9 → PrimeNeZeroCond_28
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
