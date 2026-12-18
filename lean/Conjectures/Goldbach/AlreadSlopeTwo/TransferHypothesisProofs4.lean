import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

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

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 -/

section -- P.M69673
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField modularCard
/-- 利用单调性证明基数的比较关系。 -/ private theorem univLePow_2ForCoordinate2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero, Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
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
          · exact univLePow_2ForCoordinate2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring
/-- 给出 Fintype.card (CardCarrier_2 m r) 的上界。 -/ private theorem cardLePow_22ForCoordinate2 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2ForCoordinate2 r m
/-- 改写后证明左端表达式等于 ∑ x, φ (f x) x + φ k i。 -/ private theorem updateEqSum_2ForCoordinate1 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) : ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x = ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel
/-- 改写后证明 ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x。 -/ private theorem sumBound_71ForCoordinate1 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
set_option maxHeartbeats 1000000 in
/-- 用归纳法证明条件 CardCondHeightTransferCond_2。 -/ theorem sizeAux_8 : CardCondHeightTransferCond_2 := by
  intro dualCond_7 cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj
  have hSigma : 100 ≤ L.U := hL.arithmeticAllDegreesFormLe.1
  have hn : 0 < n := hL.arithmeticAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hj1 : j + 1 ≤ n := hj
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealAux_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hValEqBy_3 : (G.r + 1) ^ (j + 1) ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj1
  have hK : Fintype.card (CardCarrier_2 (j + 1) G.r) ≤ (G.r + 1) ^ n := (cardLePow_22ForCoordinate2 (j + 1) G.r).trans hValEqBy_3
  have hrUImpl_2 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := asIdealAux_4
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrUImpl : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUImpl_2
  have hnPAux : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have hPowEqLeMulOfPosRight_4 : 24 * (n * (G.r + 1) ^ n) ≤ L.U := by rw [← mul_assoc]; exact hnPAux
  have hnn : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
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
  have hMulEq_447 : L.x ≤ L.U * L.x := by nlinarith
  have realAux_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hJ0Aux : 0 ≤ L.J := by nlinarith
  have isPreconnected12 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := dualCond_7 L hL G c₀ hF Finset.univ 0 (j + 1) (by rw [isPreconnected12]; omega) hj1
  rw [isPreconnected12] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree
  let mvPIffEval : Unit ⊕ CardCarrier_2 (j + 1) G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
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
    · have h' : B.1 = B'.1 := congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzeroA : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range mvPIffEval → j + 1 - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [mvPIffEval, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have mulLeAdd := ((cardFinset_3 L hL _ _ _ _ _).2 tree).2.2.2.1 mvPIffEval hrows hzeroA
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} := fun I => ⟨I, Finset.subset_univ I⟩
  let w2A : Unit ⊕ CardCarrier_2 (j + 1) G.r → Finset (Fin G.r) → A.psIdl := fun β J => phaseAux G.s (mvPIffEval β).1 J
  let S₀ : ℕ := ∑ I : CardCarrier_2 (j + 1) G.r, (j + 1 - I.1.card)
  have hCard4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardCarrier_2 (j + 1) G.r, (j + 1) := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardCarrier_2 (j + 1) G.r) * (j + 1) := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj1
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hAddEq_369 : j + 1 + S₀ + 2 * n ≤ L.U := by omega
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPIffEval) β
      = j + 1 + S₀ := by
    simp [Fintype.sum_sum_type, mvPIffEval, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hSubmodEqEqBy_2 : ∀ I : Finset (Fin G.r), L.J - H - 4 * (L.U * L.x) ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold smE
    nlinarith
  have hSubmodEqEqBy_3 : ∀ I : Finset (Fin G.r), smE L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have : 0 ≤ (G.ℓ + 4 * L.x) * (I.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold smE
    linarith
  have hbig : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have := hSubmodEqEqBy_2 I
    linarith
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 vars w2A
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold natDeg
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hbig I.1) hcard (fun β => (Nat.sub_le _ _).trans hj1)
    (by rw [hsum2]; omega)
  let fl := G.flag j hj
  let sa8 : Matrix (Unit ⊕ CardCarrier_2 (j + 1) G.r) (Unit ⊕ CardCarrier_2 (j + 1) G.r) A.psIdl := Matrix.fromBlocks 1 0 0 fl.g
  have hdetAux : sa8.det = fl.g.det := by
    simp [sa8, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : sa8.det ≠ 0 := by rw [hdetAux]; exact fl.unit.ne_zero
  have hDetEq_7 : logNorm sa8.det ≤ L.J := by
    rw [hdetAux]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : intHt (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [intHt, h]
    simp only [logNorm, h1, zero_div]
    exact hJ0Aux
  have hSubalgebraDistinct : ∀ β β', sa8 β β' ≠ 0 → ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPIffEval) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPIffEval) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [sa8] at h
    · simp [sa8] at h
    · have := fl.adapted I I' (by simpa [sa8] using h)
      simp only [Function.comp, mvPIffEval, Sum.elim_inr]
      omega
  have hSubmodEq_9 := ((cardFinset_3 L hL _ _ _ _ _).2 hvar).2.2.1 sa8 (fun β => (Nat.sub_le _ _).trans hj1)
    hdet0 hDetEq_7 hSubalgebraDistinct hbig (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
  let W := sa8 * Matrix.of w2A
  let zzA : Finset (Fin G.r) → ℝ := smE L.J (G.ℓ + 4 * L.x)
  have hPolyGtMap : ∀ J, W (Sum.inl ()) J = phaseAux G.s ∅ J := by
    intro J
    simp [W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, natDeg W (Sum.inl ()) v = valueAux G.s v := by
    intro v
    simp only [natDeg, valueAux, hPolyGtMap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, natDeg W (Sum.inr I) v = phaseAux_6 G.s fl.g I v := by
    intro I v
    simp only [natDeg, phaseAux_6, W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hIsUnitEqBy : ∀ (I : NumFieldFinrankCond_17 fl) J, W (Sum.inr I.1) J = matrixAux_292 fl I J := by
    intro I J
    simp [W, sa8, w2A, mvPIffEval, matrixAux_292, Matrix.mul_apply, Fintype.sum_sum_type]
  let rk : Unit ⊕ CardCarrier_2 (j + 1) G.r → ℕ := Sum.elim (fun _ => fl.cut) fl.rank
  let ord : (CardCarrier_2 (j + 1) G.r → ℕ) → Unit ⊕ CardCarrier_2 (j + 1) G.r → ℕ := fun o => Sum.elim (fun _ => j + 1) o
  let cardCarrier_3 : (CardCarrier_2 (j + 1) G.r → ℕ) → ℝ := fun o => (j + 1) * L.J + ∑ I, (o I : ℝ) * zzA I.1
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ (j + 1) - 3 + 1 + 1
  let padicAlgCl_3 : (CardCarrier_2 (j + 1) G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hPowEqBy_216 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast hPowEqLeMulOfPosRight_4
  have hPowEq_496 : (j : ℝ) + 1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hj1.trans hnn
  have hMulEqBy_51 : ∀ o : CardCarrier_2 (j + 1) G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |cardCarrier_3 o| ≤ L.U * L.J := by
    intro o ho
    have hAevalGtElim : 0 ≤ ∑ I, (o I : ℝ) * zzA I.1 := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx0.trans (hbig _))
    have hQ1Aux : ∑ I, (o I : ℝ) * zzA I.1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
      calc ∑ I, (o I : ℝ) * zzA I.1 ≤ ∑ I, (o I : ℝ) * L.J := Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hSubmodEqEqBy_3 _) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
            gcongr
            exact_mod_cast ho.trans hCard4
    have hD0 : 0 ≤ cardCarrier_3 o := by
      simp only [cardCarrier_3]
      have : 0 ≤ ((j : ℝ) + 1) * L.J := mul_nonneg (by positivity) hJ0Aux
      linarith
    have hk1Aux : ((j : ℝ) + 1) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hPowEq_496 hJ0Aux
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J := mul_le_mul_of_nonneg_right hPowEqBy_216 hJ0Aux
    have hupAux : cardCarrier_3 o ≤ 2 * (((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J) := by simp only [cardCarrier_3]; linarith
    rw [abs_of_nonneg hD0]
    linarith
  have hFieldEqPow : ∀ (a : ℕ) (o : CardCarrier_2 (j + 1) G.r → ℕ), ∑ I, o I ≤ S₀ → ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + 1 + S₀ := by
    intro a o ho
    refine (sumBound_71ForCoordinate1 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hq1Aux : (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) :=
    calc (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ (c₀ + 3) * (G.r + 1) ^ n := Nat.mul_le_mul_left _ hValEqBy_3
      _ ≤ (3 * (c₀ + 1)) * (G.r + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by ring
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) := Nat.le_mul_of_pos_left _ hn
  have hPowEqLeSelfPow_4 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hPowEq_29 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
    refine le_trans (le_of_eq ?_) hcnt; ring
  have hLeOrGtEq : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := Nat.le_mul_of_pos_left _ hn
  have hc₁ : c₁ ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by simp only [c₁]; omega
  have hAddEqBy_85 : c₁ + 8 * S₀ + 10 ≤ L.U := by omega
  have hAddLeFoldl : ∀ (a : ℕ) (o : CardCarrier_2 (j + 1) G.r → ℕ), (∀ I, o I ≤ j + 1) → ∑ I, o I ≤ S₀ →
      L.ParTest zzA (fun β : {β // a ≤ rk β} => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) := by
    intro a o hle ho
    refine ⟨?_, hbig, ?_, ?_, hMulEqBy_51 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj1
      · exact (hle I).trans hj1
    · have := hFieldEqPow a o ho
      omega
    · have : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have hlh : varLocalHeight (1 : A.psIdl) ≤ L.J := by
    have h : house (1 : A.F) = 1 := by simpa using house_pow (1 : A.F) 0
    have h1 : varLocalHeight (1 : A.psIdl) = 0 := by simp [modularCard.varLocalHeight, h]
    rw [h1]
    exact hJ0Aux
  have hMulEqBy_78 : 5 * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by linarith
  have hstepA : ∀ (a : ℕ) (I : CardCarrier_2 (j + 1) G.r) (o : CardCarrier_2 (j + 1) G.r → ℕ), a < fl.cut → fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j + 1) → ∑ I', o I' ≤ S₀ →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) → L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (cardCarrier_3 (Function.update o I (o I - 1))) (padicAlgCl_3 (Function.update o I (o I - 1))) := by
    intro a I o invAux hIntegrableGt hI0 hlowAux hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hHahnSeriesEq : (L.U : ℝ) ^ 15 * L.x ≤ zzA I.1 - 5 * L.x := by
      have := hSubmodEqEqBy_2 I.1
      simp only [zzA]
      linarith
    have hOneEq_12 : zzA I.1 - 5 * L.x ≤ 2 * L.J := by
      have := hSubmodEqEqBy_3 I.1
      simp only [zzA]
      linarith
    have dirAux_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (zzA I.1 - 5 * L.x) → ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)) ∧
          ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β F = if α = β then (N : A.psIdl) * 1 else 0 := by
      intro N hN
      obtain ⟨c, hvalAux, hform, hAddBd17, hc⟩ := fl.shift I
      have hInvAux_2 : ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β
          (fun l => N * c l) = (N : A.psIdl) * natDeg W β.1 c := by
        intro β
        simp only [natDeg, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨fun l => N * c l, fun l => ?_, fun β => ?_⟩
      · show |((N * c l : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)
        by_cases hl : l.card = I.1.card
        · have hclAux : |c l| ≤ 1 := by simpa [hl] using hc l
          have hcl' : |(c l : ℝ)| ≤ 1  := by exact_mod_cast hclAux
          have hzlImpl : zzA l = zzA I.1 := by simp only [zzA, smE, hl]
          calc |((N * c l : ℤ) : ℝ)| *    Real.exp (5 * L.x)
              = |(N : ℝ)| * |(c l : ℝ)|   * Real.exp (5 * L.x) := by push_cast; rw [abs_mul]
            _ ≤ Real.exp (zzA I.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
            _ = Real.exp (zzA l) := by rw [hzlImpl, mul_one, ← Real.exp_add, sub_add_cancel]
        · have hclAux : c l = 0 := by simpa [hl] using hc l
          simp only [hclAux, mul_zero, Int.cast_zero, abs_zero, zero_mul]
          positivity
      · rw [hInvAux_2]
        rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNeA : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNeA, ↓reduceIte]
          change (N : A.psIdl) * natDeg W (Sum.inl ()) c = 0
          rw [hWl, hvalAux (by omega), mul_zero]
        · change (N : A.psIdl) * natDeg W (Sum.inr I') c = _
          rw [hWr]
          by_cases hIooEq : I' = I
          · subst hIooEq
            simp [α, hform]
          · have hNeA : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hIooEq this.symm
            simp only [hNeA, ↓reduceIte]
            rw [hAddBd17 I' (lt_of_le_of_ne ?_ fun h => hIooEq (fl.rank_inj h).symm), mul_zero]
            have : a ≤ fl.rank I' := hβ
            omega
    have hBaseEq_5 := cardFinset_2 L hL hF.base.1 zzA (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α 1 (zzA I.1 - 5 * L.x) (cardCarrier_3 o) (padicAlgCl_3 o)
      (hAddLeFoldl a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hFieldEqPow a o hsum; omega) hI0 one_ne_zero hlh hHahnSeriesEq hOneEq_12 dirAux_11 hS
    have hsh := ((cardFinset_3 L hL _ _ _ _ _).2 hBaseEq_5).2.1
    have hordAux : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) = fun β => ord (Function.update o I (o I - 1)) β.1 := by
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
    have hs1 := updateEqSum_2ForCoordinate1 o I (o I - 1) (fun k _ => k)
    have hs2Aux := updateEqSum_2ForCoordinate1 o I (o I - 1) (fun k I' => (k : ℝ) * zzA I'.1)
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Aux
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (CardCarrier_2 (j + 1) G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j + 1) ∧ ∑ I', o I' ≤ S₀ ∧
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o)
  have hCutRank : ∀ a I o, a < fl.cut → fl.rank I = a → o I ≠ 0 → Inv a o → Inv a (Function.update o I (o I - 1)) := by
    rintro a I o invAux hIntegrableGt hI0 ⟨hlowAux, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepA a I o invAux hIntegrableGt hI0 hlowAux hle hsum hS⟩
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
    · have := updateEqSum_2ForCoordinate1 o I (o I - 1) (fun k _ => k)
      omega
  have hiterA : ∀ a I (k : ℕ) o, a < fl.cut → fl.rank I = a → o I = k → Inv a o → Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o invAux hIntegrableGt hk h
      have h1 := hCutRank a I o invAux hIntegrableGt (by omega) h
      have h2 := ih _ invAux hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  let cardAux_144 : CardCarrier_2 (j + 1) G.r → ℕ := fun I => j + 1 - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, ((j + 1 - x.1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) x.1 ≤ cardCarrier_3 cardAux_144 := by
    rw [← Fintype.sum_of_injective mvPIffEval hrows
      (fun β => ((j + 1 - (mvPIffEval β).1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) (mvPIffEval β).1) _
      (fun x hx => by simp [hzeroA x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j + 1 - (mvPIffEval (Sum.inl u)).1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) (mvPIffEval (Sum.inl u)).1 = (j + 1) * L.J := by
      simp [mvPIffEval, smE]
    rw [Fintype.sum_sum_type, hinl]
    exact le_rfl
  have init : Inv 0 cardAux_144 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hSubmodEq_9).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hordAux : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPIffEval) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord cardAux_144 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [mvPIffEval, ord, cardAux_144]
    rw [hordAux] at h0
    refine ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ fl.cut → ∃ o, Inv a o ∧ ∀ I', a ≤ fl.rank I' → o I' = cardAux_144 I' := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardAux_144, init, fun _ _ => rfl⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho, hupAux⟩ := ih (by omega)
      obtain ⟨o', ho', hzero', hNormE⟩ : ∃ o', Inv a o' ∧ (∀ I, fl.rank I = a → o' I = 0) ∧
          ∀ I', a + 1 ≤ fl.rank I' → o' I' = cardAux_144 I' := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterA a I _ o (by omega) hI rfl ho, fun I' hI' => ?_, fun I' hI' => ?_⟩
          · have : I' = I := fl.rank_inj (hI'.trans hI.symm)
            subst this
            simp
          · have hNeA : I' ≠ I := fun h => by subst h; omega
            rw [Function.update_of_ne hNeA]
            exact hupAux I' (by omega)
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex, fun I' hI' => hupAux I' (by omega)⟩
      obtain ⟨hlowAux, hle, hsum, hS⟩ := ho'
      refine ⟨o', ⟨fun I hI => ?_, hle, hsum, ?_⟩, hNormE⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowAux I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ fl.cut by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, ⟨hlowAux, hle, hsum, hS⟩, hupAux⟩ := hout fl.cut le_rfl
  let e : Unit ⊕ NumFieldFinrankCond_17 fl → {β // fl.cut ≤ rk β} := Sum.elim (fun _ => ⟨Sum.inl (), le_rfl⟩) fun I => ⟨Sum.inr I.1, I.2⟩
  have he : Function.Injective e := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · rfl
    · have := congrArg Subtype.val h
      simp [e] at this
    · have := congrArg Subtype.val h
      simp [e] at this
    · have h' : I.1 = I'.1 := by
        have := congrArg Subtype.val h
        simpa [e] using this
      exact congrArg Sum.inr (Subtype.ext h')
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 e he (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨Sum.inl (), rfl⟩ hn
    · exact absurd ⟨Sum.inr ⟨I, hβ⟩, rfl⟩ hn)
  have hwe : (fun β : {β // fl.cut ≤ rk β} => W β.1) ∘ e = Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 fl) := by
    funext β J
    rcases β with ⟨⟩ | I
    · exact hPolyGtMap J
    · exact hIsUnitEqBy I J
  have hoe : (fun β : {β // fl.cut ≤ rk β} => ord o β.1) ∘ e = Sum.elim (fun _ => j + 1) (cardFlag fl) := by
    funext β
    rcases β with ⟨⟩ | I
    · rfl
    · exact hupAux I.1 I.2
  rw [hwe, hoe] at hfin
  have hH : ∑ I, (o I : ℝ) * zzA I.1 = cardFlagFlag fl zzA := by
    calc ∑ I, (o I : ℝ) * zzA I.1
        = ∑ I ∈ Finset.univ.filter (fun I => fl.cut ≤ fl.rank I), ((j + 1 - I.1.card : ℕ) : ℝ) * zzA I.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ => ?_
          split_ifs with h
          · rw [hupAux I h]
          · rw [hlowAux I (by omega)]
            simp
      _ = cardFlagFlag fl zzA := Finset.sum_subtype _ (fun I => by simp) _
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · show (j + 1) * L.J + ∑ I, (o I : ℝ) * zzA I.1 ≤ _
    rw [hH]
  · have h1 : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    omega
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M56272
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField modularCard
/-- 利用单调性证明基数的比较关系。 -/ private theorem univLePow_2ForCoordinate1 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero, Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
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
          · exact univLePow_2ForCoordinate1 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring
/-- 给出 Fintype.card (CardCarrier_2 m r) 的上界。 -/ private theorem cardLePow_22ForCoordinate1 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2ForCoordinate1 r m
/-- 改写后证明左端表达式等于 ∑ x, φ (f x) x + φ k i。 -/ private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) : ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x = ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel
/-- 改写后证明 ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x。 -/ private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
/-- 由定义直接得到 inlInr_4 w w' (.inl α) (.inl l) = w α l。 -/ private theorem inlInrEq_9 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : inlInr_4 w w' (.inl α) (.inl l) = w α l := rfl
/-- 由定义直接得到 inlInr_4 w w' (.inl α) (.inr l) = 0。 -/ private theorem inlInrEqZero_2 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : inlInr_4 w w' (.inl α) (.inr l) = 0 := rfl
/-- 由定义直接得到 inlInr_4 w w' (.inr α) (.inl l) = 0。 -/ private theorem inlInrEqZero {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : inlInr_4 w w' (.inr α) (.inl l) = 0 := rfl
/-- 由定义直接得到 inlInr_4 w w' (.inr α) (.inr l) = w' α l。 -/ private theorem inlInrEq_10 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : inlInr_4 w w' (.inr α) (.inr l) = w' α l := rfl
/-- 改写后证明左端表达式等于 N * phaseAux_6 s Φ.g I.1 c。 -/ private theorem matrixEqPhase_2 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : NumFieldMatrixUnitHouseData s m ℓ H T) (I : NumFieldFinrankCond_17 Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, matrixAux_292 Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * phaseAux_6 s Φ.g I.1 c := by
  simp only [matrixAux_292, phaseAux_6, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
set_option maxHeartbeats 1000000 in
/-- 用归纳法证明条件 CardCondHeightTransferCond_5。 -/ theorem sizeAux_13 : CardCondHeightTransferCond_5 := by
  intro cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj C iC fractionRing_15 ω z o c D hNCImpl hz ho hD hc hS
  have hSigma : 100 ≤ L.U := hL.arithmeticAllDegreesFormLe.1
  have hn : 0 < n := hL.arithmeticAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U := le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealAux_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hnPAux : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have hPowEqLeMulOfPosRight_4 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have h10Aux : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (CardCarrier_2 (j + 1) G.r) ≤ (G.r + 1) ^ n := (cardLePow_22ForCoordinate1 (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have hrUImpl_2 : G.r + 1 ≤ L.U := by omega
  have hrUImpl : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUImpl_2
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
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
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have realAux_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hJ0Aux : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set grA : Finset (Fin G.r) → ℝ := smE L.J (G.ℓ + 4 * L.x) with submodEq_276
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ grA I ∧ grA I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.x * L.U := mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : grA I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [submodEq_276, smE]; ring
    rw [he]
    constructor <;> nlinarith
  have hMulEqBy_78 : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : NumFieldFinrankCond_17 Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.psIdl := inlInr_4 (matrixAux_292 Φ) fun _ : Unit => ω
    with hW
  set zzA : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim grA z with hzzImpl
  have hbig : ∀ l, L.x ≤ zzA l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ grA I
      linarith
    · exact hz b
  have hCardEqBy_93 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : NumFieldFinrankCond_17 Φ => Φ.rank I.1) + 1
  have hM : ∀ I : NumFieldFinrankCond_17 Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : NumFieldFinrankCond_17 Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : NumFieldFinrankCond_17 Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (NumFieldFinrankCond_17 Φ → ℕ) → NumFieldFinrankCond_17 Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : NumFieldFinrankCond_17 Φ, cardFlag Φ I
  have hCard4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : NumFieldFinrankCond_17 Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (NumFieldFinrankCond_17 Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let cardCarrier_3 : (NumFieldFinrankCond_17 Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (grA I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let padicAlgCl_3 : (NumFieldFinrankCond_17 Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have hFieldEqPow : ∀ (a : ℕ) (p : NumFieldFinrankCond_17 Φ → ℕ), ∑ I, p I ≤ S₀ → ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sumBound_71 (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hMulEqBy_51 : ∀ p : NumFieldFinrankCond_17 Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |cardCarrier_3 p| ≤ L.U * L.J := by
    intro p hp
    have hT0Aux : 0 ≤ ∑ I, (p I : ℝ) * (grA I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have cofNorm : ∑ I, (p I : ℝ) * (grA I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (grA I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J := Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have hT2Aux : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right hMulEqBy_78 (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) hJ0Aux
    push_cast at hnum
    have hDa := abs_le.1 hD
    have hupAux : cardCarrier_3 p ≤ L.U * L.J / 4 := by simp only [cardCarrier_3]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ cardCarrier_3 p := by simp only [cardCarrier_3]; nlinarith
    have := abs_le.2 ⟨hlo, hupAux⟩
    linarith
  have hAddLeFoldl : ∀ (a : ℕ) (p : NumFieldFinrankCond_17 Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.ParTest zzA (fun β : {β // a ≤ rk β} => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p) := by
    intro a p hle hp
    refine ⟨by omega, hbig, ?_, ?_, hMulEqBy_51 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := hFieldEqPow a p hp
      omega
    · have : padicAlgCl_3 p ≤ c + 7 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have honeA : varLocalHeight (1 : A.psIdl) ≤ L.J := by
    have h : varLocalHeight (1 : 𝓞 A.F) = 0 := by
      unfold modularCard.varLocalHeight
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact hJ0Aux
  have hstepA : ∀ (a : ℕ) (I : NumFieldFinrankCond_17 Φ) (p : NumFieldFinrankCond_17 Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p) → L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (cardCarrier_3 (Function.update p I (p I - 1))) (padicAlgCl_3 (Function.update p I (p I - 1))) := by
    intro a I p hIntegrableGt hI0 hlowAux hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have hHahnSeriesEq : (L.U : ℝ) ^ 15 * L.x ≤ grA I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have hOneEq_12 : grA I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have dirAux_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (grA I.1.1 - 5 * L.x) → ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)) ∧
          ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β F = if α = β then (N : A.psIdl) * 1 else 0 := by
      intro N hN
      obtain ⟨comapIffVal, -, hBddDegreeEq_16, hAddBd17, hcvImpl⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * comapIffVal J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * comapIffVal J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (grA J)
          have hInvAux := hcvImpl J
          push_cast
          rw [abs_mul]
          by_cases hJA : J.card = I.1.1.card
          · rw [if_pos hJA] at hInvAux
            have h1 : |(comapIffVal J : ℝ)| ≤ 1 := by exact_mod_cast hInvAux
            have hSubmodEqEq : grA J = grA I.1.1 := by simp only [submodEq_276, smE, hJA]
            calc |(N : ℝ)| * |(comapIffVal J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (grA I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (grA J) := by
                rw [hSubmodEqEq, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg hJA] at hInvAux
            have h0 : comapIffVal J = 0 := abs_nonpos_iff.1 hInvAux
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have mulLeAdd : ∀ I' : NumFieldFinrankCond_17 Φ, natDeg W (Sum.inl I') (Sum.elim (fun J => N * comapIffVal J) fun _ => 0) = N * phaseAux_6 G.s Φ.g I'.1 comapIffVal := by
          intro I'
          simp only [natDeg, Fintype.sum_sum_type, hW, inlInrEq_9, inlInrEqZero_2, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact matrixEqPhase_2 Φ I' N comapIffVal
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change natDeg W (Sum.inl I') _ = _
          rw [mulLeAdd]
          by_cases hIooEq : I' = I
          · subst hIooEq
            rw [if_pos rfl, hBddDegreeEq_16]
          · have hNeA : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact hIooEq this.symm
            rw [if_neg hNeA]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                hIooEq (Subtype.ext (Φ.rank_inj h))
              omega
            rw [hAddBd17 I'.1 hlt, mul_zero]
        · have hNeA : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg hNeA]
          change natDeg W (Sum.inr ()) _ = 0
          simp only [natDeg, Fintype.sum_sum_type, hW, inlInrEqZero, inlInrEq_10, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hBaseEq_5 := cardFinset_2 L hL hF.base.1 zzA (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (grA I.1.1 - 5 * L.x) (cardCarrier_3 p) (padicAlgCl_3 p)
      (hAddLeFoldl a p hle hsum) hCardEqBy_93 (by have := hFieldEqPow a p hsum; omega) hI0 one_ne_zero honeA hHahnSeriesEq hOneEq_12
      dirAux_11 hSp
    have hordAux : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) = fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases hIooEq : I' = I
        · subst hIooEq
          simp [α, ord]
        · have hNeA : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact hIooEq this
          rw [Function.update_of_ne hNeA]
          simp [ord, Function.update_of_ne hIooEq]
      · have hNeA : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeA]
        rfl
    rw [hordAux] at hBaseEq_5
    have hs1 := updateEqSum_2 p I (p I - 1) (fun k _ => k)
    have hs2Aux := updateEqSum_2 p I (p I - 1) (fun k I' => (k : ℝ) * (grA I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Aux
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hBaseEq_5).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (NumFieldFinrankCond_17 Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (cardCarrier_3 p) (padicAlgCl_3 p)
  have hCutRank : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p → Inv a (Function.update p I (p I - 1)) := by
    rintro a I p hIntegrableGt hI0 ⟨hlowAux, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepA a I p hIntegrableGt hI0 hlowAux hle hsum hSp⟩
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
    · have := updateEqSum_2 p I (p I - 1) (fun k _ => k)
      omega
  have hiterA : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p → Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p hIntegrableGt hk h
      have h1 := hCutRank a I p hIntegrableGt (by omega) h
      have h2 := ih _ hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (cardFlag Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + cardFlagFlag Φ grA ≤ cardCarrier_3 (cardFlag Φ) := by
      have h1 : ∑ I : NumFieldFinrankCond_17 Φ, (cardFlag Φ I : ℝ) * grA I.1.1 =
          ∑ I : NumFieldFinrankCond_17 Φ, (cardFlag Φ I : ℝ) * (grA I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [cardCarrier_3, cardFlagFlag]
      linarith
    exact ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardFlag Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : NumFieldFinrankCond_17 Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterA a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlowAux, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowAux I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, hlowAux, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => hlowAux I (hM I)
  let submoduleZMod : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hSp).2.2.2.1 submoduleZMod (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have hSphereMem := ((cardFinset_3 L hL _ _ _ _ _).2 hfin).2.1
  have hSubringEqEqLeMaxOfLeRight : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 hSphereMem).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, submoduleZMod, natDeg, Fintype.sum_sum_type, hW, inlInrEqZero, inlInrEq_10, zero_mul, Finset.sum_const_zero, zero_add])
    hbig (by omega) (fun _ => ho) hSubringEqEqLeMaxOfLeRight
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hvar).1 _ _ ?_ ?_
  · have frameAux_12 : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at frameAux_12
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [cardCarrier_3, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : padicAlgCl_3 p ≤ c + 7 * S₀ := by simp only [padicAlgCl_3]; omega
    omega
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M37929
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0 Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCond
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- 清除分母后证明关于乘方的断言。 -/ theorem lamLow {A : SmMask} {n : ℕ} {L : LiftData A n} (h : L.FieldEqSubmatrixCond) : ElimLogCond.FieldEqSubmatrixCond L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, instIsUltrametricDistMat⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, lamBinEnt, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, real18, -, -⟩, ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have modelAux_3 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [rkEqSm (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (modelAux_3.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := (one 36).trans J
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [rkEqSm (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)]) (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ coeffIffRange, ?_, ?_, by exact_mod_cast hLeTransEq_14⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, valueNeZero_2⟩, ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [rkEqSm (show 6 < 7 by norm_num), rkEqSm (show 7 < 8 by norm_num), rkEqSm (show 8 < 9 by norm_num), rkEqSm (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) real18]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [rkEqSm (show 1 < 4 by norm_num)]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12) (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (logAbs (by linarith)).1 ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 12 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (rkEqSm (show 18 < 60 by norm_num)) xNeZeroIsHomogeneousXNotMem
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, logAux_6, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 60 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have hT : L.J ≤ L.top := hJA.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have pSL : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.hValuePos_2.le
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17 pSL
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith) (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) valueNeZero_2) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨valueNeZero_21.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 30 by norm_num)]
  · intro r e tendstoGtAtTop e0 he r₁ r₂
    rw [eK, LiftData.κ₁, ← hε] at *
    have hMulEqBy_9 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1 (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.hValueNonneg_3 (by positivity)) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hAevalEq_11]; ring
    have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [rkEqSm (show 5 < 25 by norm_num), one 5]) (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) valueNeZero_21.le).trans_eq (by rw [hAevalEq_11]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 := fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) (sq_nonneg ε))
    have hHeight_3 := w (show 6 < 9 by norm_num)
    have hHeight_2 := w (show 7 < 9 by norm_num)
    have hHeight := w (show 8 < 9 by norm_num)
    have hHeight_4 := w (show 9 < 10 by norm_num)
    have hPowEq_196 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (rkEqSm (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨valueNeZero_21, lo, by linarith, by linarith, by linarith⟩
/-- 分情况证明条件 TypCondCardCondCond。 -/ theorem housePoint : TypCondCardCondCond := by
  intro algMapGt house point move boxFrame finishAux_8 mulReal finish A n L hN 𝒜 _ _ z z' w j u D c ok completionE u0 hu lift Z hElimGt
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.psIdl) = finsuppEqAdd w 0 := by
    funext b l
    cases b <;> cases l <;> simp [finsuppEqAdd]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, un⟩ : ∃ K, ElimLogCond.FieldEqSubmatrixCond L K := ⟨_, lamLow hN⟩
  have M := algMapGt L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cUA : (c : ℝ) ≤ L.U := by exact_mod_cast ok.logLeRk
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have evalEqZero_3 : L.S.FamA Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.facBd P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalAux_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalAux_81]
    omega
  have atTopAlgebraMap : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxFrame Z _ L.x hElimGt).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [completionE α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using atTopAlgebraMap
  have msLeVolume : ∀ v : Fin (K + 2), ∃ y', A.FamInter L.ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := fun v => by
    unfold ncardCard
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, opTgt⟩ := A.suppLeDist fin lab.exComputableCase 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, opTgt⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj opTgt using msLeVolume
  obtain ⟨C⟩ := L.S.bGt.evalEqMap.cardAux_4 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [aevalAux_81, aevalAux_81] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.valStrictBd _, TransIsLtOne.mapTopBot (obj v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.actAbsEq (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, minEqQ]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hByEq_47 : modularCard.varLocalHeight (u : A.psIdl) ≤ L.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cUA un.height.1
  have red := finishAux_8 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (hSumEqBy.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.lamBinEntropy_2.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.lamBinEntropy_2.1]) fun _ _ h => h
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) → ∀ E, ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFil P (g v • y)) (L.S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (g v • p v)) (ncardCard v • A.reduceFil P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hElimGt.1 (off v) (shiftGt_3 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← SmMask.resE, show (ncardCard v • g v • y : A.M.F) = g v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm]
      refine ((SmMask.distBd3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_smul]
      exact opTgt v⟩
  have frames : ∀ P ∈ L.S.W, MatrixCond_2 P (finsuppEqAdd w 0) → ∀ t, MatrixCond_2 P (finsuppEqAdd w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := evalEqZero_3 P hP
    have := ((point L.S P _ E hP f hE.1).mvPDvdEval (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show matrixAux_31 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (finsuppEqAdd w 0) = finsuppEqAdd w t by
      funext b l; cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_31]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), ncardCard v := ⟨_, rfl⟩
  have algMap6 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, minEqQ]
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (C.rHBd u))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (g v • p v)) (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) ≤ k * (c * L.ε + L.ε / 2) := fun P hP h E hE => by
      have := distLeAdd_20 (x := A.reduceFil P (C.rHBd u)) (s := (u : A.psIdl)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (oneInf P hP h.1 E hE).1 (oneInf P hP h.1 E hE).2 h.2.2.2
      rw [algMap6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.rHBd u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardAux_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2) un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, dist12⟩ := evalEqZero_3 P hP
    have hE : ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨dist12.1, dist12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvP4 (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right cUA un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j)).2
    have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (oneInf P hP h E hE).1 (oneInf P hP h E hE).2 hx mulReal tendstoGtAtTop small
      (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.reduceFil P (C.rHBd u)).negShift = radius (C.rHBd u).negShift := by
      rw [L2F.negShift, SmMask.resE2, ← SmMask.res9, SmMask.res3, L2F.negShift]
    have up : radius (C.rHBd u).negShift ≤ k * (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triA : radius (A.reduceFil P (C.rHBd u)) ≤ _ + RMA.radius (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) :=
        dist_triangle (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) 0
      rw [SmMask.res3, val3, (hr u).1] at triA
      linarith [L2F.rBd2 hm (C.rHBd u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumBound_17 : ∑ v, radius (g v • p v).negShift ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ => ?_).trans_eq ?_
      · have triA : radius (p v) ≤ _ + RMA.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
        rw [val3] at triA
        linarith [L2F.rBd2 hm (g v • p v), exMatFull (g v) (p v), opTgt v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
        simp
        ring
    rw [statement_eq_proof_type] at low
    have mvPA := L.S.hValueNonneg_3
    have mvP4 := mulBd15 (S := ∑ v, radius (g v • p v).negShift) (valNN _) k.coe_nonneg (by linarith [un.placeForm.1]) valueNeZero_21 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le]) (by positivity) G₁ G₂
    have law := L.S.bGt.evalEqMap.mvP4 C u u0 neg
    have := mul_le_mul_of_nonneg_left mvP4 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [algMap6] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) (C.rHBd u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algMap6]; positivity) (L.S.bGt.evalEqMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M48581
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF
/-- 求出 (J ^ (1 / 20 : ℝ)) ^ k 的等价表达式。 -/ private theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring
/-- 逐步推得 ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u。 -/ private theorem powLeExp_18 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have hAlgNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle
/-- 给出 √(Real.binEntropy q + q * (x * (11 * t))) 的上界。 -/ private theorem binEntropyLePow_4 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (hNu : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (hq0Aux : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) : √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have ht0Aux : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have hq1Aux : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt hq0Aux
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1Aux
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have subNeZero : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, subNeZero]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) := (add_le_add) (APF.ResGeo.AbsLeEqCard.binLeMul hq0Aux hq1Aux)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have hWithZeroEq_2 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num
/-- 构造满足对数条件的 𝒬。 -/ private theorem logLtCard {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (hJA : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have hPowEqBy_164 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have h6Aux := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at h6Aux
    linarith
  refine ⟨Arithmetic.E.primes5 e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, hq1Aux, hq2Aux⟩ := Arithmetic.E.PairUpper.powBoundAux_135 he0 hq
    have hMulLeMulOfNonnegLeftEq_6 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (hMulLeMulOfNonnegLeftEq_6.trans hq1Aux), ?_⟩
    have hq0Aux : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp hq0Aux]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := hq2Aux
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [Arithmetic.E.PairUpper.cardEq_44]
    have hc := Arithmetic.E.PairUpper.ExpBd.oneLeLeTrans2 e hPowEqBy_164
    have hE1Bound : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ hE1Bound (by norm_num)
      _ ≤ _ := hc
/-- 清除分母后证明条件 CardCondCond_10。 -/ theorem hcardPar : CardCondCond_10 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hlam, hLamEqFieldSimp, -, ⟨hLogNonneg_6, -, -⟩, -, hHcard, hByEq_2, htrAux, hcard, hHcard_3, hHcard_6, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, hNLeQ, hParEq, hUt⟩, -, -, ⟨hcongAux_3, hdegAux⟩, ⟨-, -, htLeRk, -⟩, -⟩ := hP.par
  have hLog9 := hP.facBd.logBd7
  obtain ⟨polynomialEqMvPolynomial, hAbove, filterGtElim, hAbove_3, hCardEquiv, -, hAbove_2, eη⟩ := hP.above.eq
  have hN := hP.num
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.hJBound
  have hJ0Aux : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have hpowA := powEq_50 hJ0Aux
  have subNeZero_2 : w ^ 20 = J := by rw [hpowA]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [hpowA]; norm_num
  have e4 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [hpowA]; norm_num
  have e5 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [hpowA]; norm_num
  have hPowEq_90 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [hpowA]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans hLogNonneg_6
  have hSigma : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast hSigma
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have hvAux : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hPowEqOneLePow_6 : (8 : ℝ) ≤ V := by exact_mod_cast hParEq
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNEq_2 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using hNEq_2 1 (by norm_num)
  have ht1Aux : 1 ≤ t := hu1.trans hut
  have ht0Aux : 0 ≤ t := by linarith
  have hl1Aux : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans hlam
  rw [e2] at hLamEqFieldSimp
  rw [e4] at hHcard_3
  rw [e5] at hHcard_6
  have htwAux : t ≤ w := by
    have hPowEqPowBound_2 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := hLamEqFieldSimp
    nlinarith only [hPowEqPowBound_2, ht0Aux, hw1]
  have valuationAux_86 : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1Aux)).trans hLamEqFieldSimp
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (hNEq_2 k hk).trans htwAux
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have hPowEq_315 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w := fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have hJV : J ≤ V * J := le_mul_of_one_le_left hJ0Aux (by linarith)
  have hMaxEqLeMaxRight_7 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [hNEq_2 2 (by norm_num)]
  have hWithZeroEq : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have hMulLeMulOfNonnegRightEq_35 := mul_le_mul_of_nonneg_right hnt ht0Aux
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := powLeExp_18 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨hSigma, hn, hMulLeU_2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ht1Aux, ?_⟩, ⟨?_, hdegAux, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (hNEq_2 30 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans hlam)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [hCardEquiv, hAbove_3]
    linarith [hN.zilberHeights.1, hN.zilberHeights.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hCardEquiv, hAbove_3]
    exact hN.zilberHeights.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hl1Aux
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have zModCastHom_3 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := hNEq_2 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Aux (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.ratFuncSubmodule := hHcard_3
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have dep132 := hPowEq_315 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.algIndepEqZero ≤ 1
    exact htrAux.trans ((div_le_one (by linarith)).2 ht1Aux)
  · change 2 * U ^ 13 < S.pmin
    rw [hAbove]
    have hp := hN.pmin
    rw [← subNeZero_2] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 3) ≤ V * J
    rw [polynomialEqMvPolynomial]
    have relIndexAux_2 := hNEq_2 60 le_rfl
    refine le_trans ?_ hJV
    calc (U : ℝ) ^ 60 * (2000 * (S.ratFuncSubmodule : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.ratFuncSubmodule : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90]
    have hl' : S.lamBinEntropy_2 ≤ 24 * (w ^ 20) ^ 5 := by rw [subNeZero_2]; exact hByEq_2
    have zModCastHom_3 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, hPowEq_90, ← subNeZero_2]
    have hOrderBd := hPowEq_315 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.ratFuncSubmodule * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90, ← subNeZero_2]
    have dep131 := hPowEq_315 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact hPowEq_315 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [hPowEq_90]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [subNeZero_2]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hWithZeroEq
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.real18 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [filterGtElim, hN.real18]
    have hInjectiveEqBy : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact hNEq_2 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.real18
    rw [filterGtElim, hN.real18]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) → (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.binBd q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q hq0Aux hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [hNEq_2 2 (by norm_num)]
    have hs := binEntropyLePow_4 hu hN1 hNe hn1 hnuImpl (hNEq_2 20 (by norm_num)) h2u hxt hq0Aux hq
    rw [← hN.real18, ← filterGtElim] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold SubRead.binBd
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.real18)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ hJV
    have pointsAux_13 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ ht1Aux (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · exact htLeRk.trans hJV
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ ht1Aux (by norm_num))
  · change FinSupportMonomMvPolyData A S.c₀
    rw [polynomialEqMvPolynomial]
    exact hP.elimA3
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have hPowBound_96 := hPowEq_315 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧ A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have hMvPolyEqCoeff : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 hLog9
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := hcongAux_3
        unfold indicator2 at this
        omega
      unfold SmMask.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have hUe : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := hNEq_2 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, offAux, hOff_3⟩ := logLtCard hde (by linarith) hMvPolyEqCoeff hUe (by linarith)
    refine ⟨𝒬, offAux, lt_of_le_of_lt ?_ hOff_3⟩
    have h0 : 0 ≤ A.dim := by linarith [A.one_le_dim]
    gcongr
    rw [hPowEq_90, ← subNeZero_2, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M18086
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 逐步推得 0 ≤ RLat.rel S T 等条件。 -/ private theorem relNonneg_3 (A : SmMask) (S T : A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  refine ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq hm)
/-- 逐步推得 radius (L2F.ofLatEl T).negShift ≤ 1。 -/ private theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
set_option maxRecDepth 5000 in
/-- 以 K.erA 2 * K.J 为上界。 -/ private theorem addLeMul_13 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) :
    4 + 2 * (K.erA 3 * K.J) + 2 * (K.erA 10 * K.J) + K.erA 10 * K.J + K.J * (2 * K.erA 60 + 1 + 2 * K.erA 10) + 2 * K.erA 4 * K.J ≤ K.erA 2 * K.J := by
  have hJA := hK.oneBound_6
  have relIndexAux_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundAux_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundAux_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundAux_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.erA 3 + 2 * K.erA 4 + 5 * K.erA 10 + 7 * K.erA 60 ≤ K.erA 2 := by
    linarith [hK.valPos4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA)
  have hprodA := mul_nonneg (sub_nonneg.2 relIndexAux_2) (zero_le_one.trans hJA)
  nlinarith
/-- 逐步推得 ExpLogCond K q PrimrecConstCond 2 z。 -/
private theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} {K : RealDep A n} {q : Nat.Primes} {PrimrecConstCond : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : ExpLogCond K q PrimrecConstCond 1 z) : ExpLogCond K q PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
set_option maxRecDepth 5000 in
/-- 用多项式估计证明条件 DepCondLiouvilleCond_4。 -/ theorem cornerDep : DepCondLiouvilleCond_4 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz rulesAux_11 hω hValueEqZero_44 hx hx' htLeRk hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesAux_11
  have hJ0Aux : 0 ≤ K.J := hK.valuePos_3.le
  set ω' : InrD dep → ℝ≥0 := fun β => ω (G.InrD.submatId β)
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hLeTransEq_102 : saMvP2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) htLeRk
  have hLeTransEq_112 : saMvP2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) htLeRk
  have hBallMembership_2 := (liouvilleAux_10 a hK hS V x hx hLeTransEq_102).1
  have hAlgebraMapNeNeEq := (liouvilleAux_10 a hK hS V x' hx' hLeTransEq_112).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixEq_68 := liouvilleAux_2 K hK a.F (K.mvPIffEval (mat2 dep))
  have hMonoEq_38 := hMatrixEq_68.mono _ _ _ (K.erA 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLeLeOneInvPosLe (by norm_num))
    (by norm_num) (hK.oneLePow 10)
  have logAux_154 := hTwist_2 _ hMonoEq_38
  have hELeL : ∀ T, A.poly2 a.q a.Λ T + K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift - K.erA 10 * K.J ≤ A.poly2 a.q p T := by
    intro T
    have hΛ := K.S.bGt.twist.ind a.q a.Λ T 1 a.intE
    have hp := K.S.bGt.twist.ind a.q p T 1 hTwist
    simp only [SmMask.logAux_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logAux_154.2 (L2F.ofLatEl T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A T)
      (mul_nonneg (hK.valPos4 10).le hJ0Aux)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.poly2 a.q p T ≤ K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift + K.erA 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleAux_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
    · exact liouvilleAux_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
  have equivFin5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.erA 60 + 1 := by
    obtain ⟨hPolyGtMap, -, -, hpullImpl, -⟩ := (liouvilleAux_6 K).2 dep z 0
    rw [zero_add, hPolyGtMap] at hpullImpl
    have hoff : saMvP (submodAux_21 (a.mv z) a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.submodMatrixDep z (mulLeMulOfNonnegRight_3 hz)
    have h₁ := hMatrixEq_68.carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) (a.mv z) _ _ _ 99 1 1 a.hElimGt.1 hoff
      hpullImpl hrep
    have h₃ : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.erA 60) 99 1 := by
      have := liouvilleAux_9 K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, hPolyGtMap] at this
    have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt
      (liouvilleAux K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedImpl := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedImpl
      omega
    have hd := liouvilleAux_3 K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subA 0 ω' γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓ (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.exFilter]
      exact A.arActA.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe K.S.c₀ K.J ((V.subMemL 0 ω' γ : ℤ) : ℝ) (K.erA 3 * K.J) (K.erA 10 * K.J)
    (K.erA 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.bGt.twist hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Aux hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFin5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A (x.eval V.val) (x'.eval V.val)
  have hXEq_4 : a.matDep2 0 (x'.eval V.val) = A.poly2 a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matDep2, a.exFilter]
  have hEvalEqPoly : a.matDep2 z (x.eval V.val) = A.poly2 a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMemL 0 ω' γ : ℤ) : ℝ) * RLat.rel (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.erA 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Aux) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valPos4 4).le) hJ0Aux) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Aux
  have hE := addLeMul_13 hK
  rw [hXEq_4, hEvalEqPoly]
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M20773
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZMod2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 证明l的比较关系。 -/ private theorem sumBound_106 {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)
/-- 证明积的归属条件。 -/ private theorem sumGt_18 {A : SmMask} {n : ℕ} {S : SubRead A n} (hS : MonoAndAllPData S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.PrA → Prop) : ∀ l : List α, (∀ x ∈ l, S.EvalGtNcard (sz x * c) (r x)) → S.EvalGtNcard ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]
/-- 逐步推得条件 DepLiouville。 -/ theorem varHouse : DepLiouville := by
  intro varArith house depCond_8 boxFrame liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V 𝒲 M ep3 hsum hM hLogEqBy_33
    M' hM' hLogNonneg_7
  have hL := varArith K.S
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcard (saMvP2 x * (4 * K.μ)) fun P =>
      ∀ E, ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.polyE P (x.eval V.val)) (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E) ≤
          saMvP2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : saMvP2 x ≤ K.Q := (sumBound_106 saMvP2 hx).trans hsum
    have h9Aux : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundAux_13 (by norm_num)
    have htLeRk : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Aux; omega
    have hTSubsetIcc := (liouvilleAux_8 a hK hS).1 V.val (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).2) (ep3 x hx)) htLeRk
    exact hL.mono hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallAux := sumGt_18 hL saMvP2 (4 * K.μ) _ 𝒲 injectiveWord
  have hunit := hL.unit M (K.Q * K.J) hM hLogEqBy_33
  have hPowerSeriesDistinct := hL.unit M' K.J hM' ((house M' M').2.1.trans hLogNonneg_7)
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, hMemCons_2⟩, realAux_31⟩ :=
    hL.cardAux_4 (hL.and (hL.and (hL.and hallAux hunit) hPowerSeriesDistinct) (hL.ne a.q)) (hK.xLtCard (by
      have h1 : ((𝒲.map saMvP2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hJA : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num))
          hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundAux_83
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.valuePos_3.le hK.leTransOnePosLe_2
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  have hcard := (depCond_8 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((boxFrame K hK).2 a.F a.wittVec4 a.hElimGt hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPW
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPW, realAux_31, hPowBound_76, hMemCons_2, E, hEImpl.1, fun x hx => ?_⟩
  have hd := hMemCons x hx E hEImpl
  have hvAux : RLat.val (A.polyE P (x.eval V.val)) = RLat.val (x.eval V.val) := A.finrankBoundPolynomialIdentity P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 := one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  rw [← hvAux]
  refine (RLat.subBd _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
