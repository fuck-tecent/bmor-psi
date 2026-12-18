import Conjectures.Goldbach.AlreadSlopeTwo.DegreeContinuity
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits4
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders2
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders3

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

/-! 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 利用局部秩和赋值的估计，控制群作用下次数的变化。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 -/

section -- P.M27997
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 求出 ∑ i ∈ Finset.Ioc m k, f i 的等价表达式。 -/ theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
/-- 求出 ∑ i ∈ Finset.Ioc m n, f (i + c) 的等价表达式。 -/ theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
/-- 改写后证明和的比较关系。 -/ theorem stepEq_31 {A : AGG} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) = if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
/-- 求出 ∫ c, χ (y.step c) 的等价表达式。 -/ theorem stepEq_58 {A : AGG} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have toExt19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) := (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExt19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have hR0Aux : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0Aux : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M → ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i => χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) = ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) := Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm
/-- 逐点验证左端表达式等于 L2F.const (max (min c a) (c + -(k : ℝ)))。 -/ theorem constEq_7 {A : AGG} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith
/-- 分情况证明条件 PrimesIntegralEqCond。 -/ theorem subBoundSub : PrimesIntegralEqCond := by
  intro A d q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) := hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hStepEqEq := stepEq_58 hlab a L (fun S => d.deg S) d.degEqZero d.degEqZero2
  have fEqSum := stepEq_58 hlab a L (fun S => A.grpPrimes q S n) (subEqZero5 q n) (subEqZero4 q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 := Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [ArakDeg.D]
    linarith
  · have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
      have e := L2F.distEqPow3 hm y (L2F.mom1 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
    calc radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift
        ≤ dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (L2F.const (max (min (L2F.mom1 y) (a : ℝ)) (L2F.mom1 y + -((L : ℝ≥0) : ℝ)))) := L2F.distBd72 hm _ _
      _ = dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (L2F.const (L2F.mom1 y) : A.M.F)) := by rw [constEq_7]
      _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
      _ = radius y.negShift := center
  · intro P
    apply L2F.ext
    funext c
    rw [AGG.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image (fun j : ℤ => poly2 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L)) (fun j : ℤ => poly2 d q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), poly2 d q n (y.step (i : ℝ)) = ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.grpPrimes q (y.step c) n) = Real.log q * (∫ c, A.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [logAux_2, ArakDeg.D]
    rw [stepE5 q existsRangeAtTop.1 hn, stepE5 q hfin.1 hn]
    linarith
end Arithmetic.E.ValMvP
end
end

section -- P.M80397
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 以 PadicPure.rangeA2 E ℓ 为上界。 -/ theorem factorizationBound_2 (h5 : matrixLeSubmod) {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k) {s : ℤ} {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) : ∑ a ∈ W, AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
      ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicPure.rangeA2 E ℓ := by
  set f : ℤ → ℝ := fun a => AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h0] at h
  have hI1 : BinFm.IntStep (E.rHBd ((s : ℚ), 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h1] at h
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0,         e1, CSys.subA]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0, AGG.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hvAux : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) ≤ A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have complexAux_9 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hvAux] at complexAux_9
    have hNeA : A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) ≠ ⊤ := AGG.matNe ℓ (d.summable _ _ (AGG.finA E.toData E.fin (j + 1)))
    simp only [hf, AddNeTopLeAdd.relOver5, AGG.toRealE]
    push_cast
    exact ENNReal.toReal_mono hNeA complexAux_9
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a := (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) := Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := Finset.sum_le_sum hinAux
    _ = PadicPure.rangeA2 E ℓ := rfl
/-- 逐步推得条件 ArithCond_153。 -/ theorem boundCondLogRel : ArithCond_153 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => BdH.logRel A u G ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubmod d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
              ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, BdH.logRel, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * PadicPure.rangeA2 E ℓ := Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (factorizationBound_2 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, PadicPure.rangeA2 E ℓ * Real.log ℓ := Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubmod d E := h1 A d k E h0 _
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubmod d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.E.ValMvP
end
end

section -- P.M28645
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 求出 (A.pl q).b (L2F.ofLatEl T) n 的等价表达式。 -/ theorem stepIocEq_2 {A : AGG} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q} (hn : (A.pl q).intE n = 0) :
    (A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e : (fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) = (Set.Ioc 0 1).indicator fun _ => A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn, Set.indicator_of_notMem (show a ∉ Set.Ioc (0:ℝ) 1 from fun h => h.1.not_ge h₀)]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n, Set.indicator_of_notMem (show a ∉ Set.Ioc (0:ℝ) 1 from fun h => h.2.not_gt h₁)]
  have fin : (Set.range (L2F.ofLatEl T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2F.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2F.stepEqS T h₀ h₁]
    · simp [L2F.stepEqBot3 T h₁]
  rw [stepE5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 改写后证明 (A.pl q).b 0 n = 0。 -/ theorem boundedDegreeMvPoly_7 {A : AGG} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 逐步推得条件 T2A。 -/ theorem hnLog : T2A := by
  intro A d q n n' hn hn'
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := CSys.ClCmp.distUnit (T := (A.pl q).T) (A.isPurerank q T).1 n n'
    simp only [poly2, grpPrimes]
    rw [show d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n.pt.1 - (d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.limTop2 (A.realize q T) n.pt.1 - (A.pl q).T.limTop2 (A.realize q T) n'.pt.1) by ring, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL y 0).2.2.2.2 n n' hn hn'
    rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
    simp only [logAux_2]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.pl q).intEqZero
    rw [(A.pl q).valEqZero16, (A.pl q).valEqZero16, sub_zero, sub_zero, stepIocEq_2 q S hn, stepIocEq_2 q T hn] at h
    have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
      refine (L2F.distBd2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valNonneg4 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).distBd13 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ diffExp
    simp only [logAux_2]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matEqDist y w).1 diffExp
    simp only [logAux_2]
    linarith
/-- 用线性估计证明条件 SpanAct。 -/ theorem logLogNatCastNonneg_2 : SpanAct := by
  intro A d q n hn
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero sr8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul2 c 0 (L2F.ofLatEl T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2F.ofLatEl T) n
    rw [L2F.natAbsEqX] at hD hb
    simp only [logAux_2, poly2, hD, hb, d.degE, stepIocEq_2 q T hn]
    ring
  · have hy' : StepLog y 1 R := suppMonomialIff.2 hy
    have hz' : StepLog z 1 R := suppMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero sr8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarBd3 one_pos xEqZero sr8 hy' hz' q n hn) diffExp
    have part := (d.summGtLog2 one_pos xEqZero sr8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakDeg.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [logAux_2]
    linarith
end Arithmetic.E.ValMvP
end
end

section -- P.M94310
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 给出 AddNeTopLeAdd.relOver5 ℓ φ U U' 的上界。 -/ theorem eNNRealToRealMonoLe_3 {A : AGG} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopLeAdd.relOver5 ℓ φ U U' ≤ AddNeTopLeAdd.relOver5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe h _))
/-- 证明 q ∉ valEqZero7 m。 -/ theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valEqZero7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))
/-- 以 boundCondPrimesLog A q U U' 为上界。 -/ theorem logBound_430 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {U U' : A.M.Sub Unit} (hU : A.StepGen U)
    (hU' : A.StepGen U') {s : Finset Nat.Primes} (hs : q ∉ s) : ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤ boundCondPrimesLog A q U U' := by
  have h : Real.log q * A.locJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith
/-- 改写后证明对数的比较关系。 -/ theorem logBound_231 {A : AGG} (d : ArakDeg A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) {U U' : A.M.Sub Unit}
    (hU : A.StepGen U) (hU' : A.StepGen U') : Real.log m * φ * rel U U' - BdH.logRel A m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BdH.SumSubtypeOfMemLogNatEqSumTheory.logEq_13]
  simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU'
/-- 逐步推得条件 PrimesSubCond。 -/ theorem hUUnfold : PrimesSubCond := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BdH.logRel
    exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BdH.logRel A m φ (U ⊔ U') V ≤ BdH.logRel A m φ U V + BdH.logRel A m φ U' V + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd76 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BdH.logRel A m φ V (U ⊓ U') ≤ BdH.logRel A m φ V U + BdH.logRel A m φ V U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd75 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) := fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
    have hq' : q ∉ Finset.univ.biUnion fun f => valEqZero7 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => qNotMem (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_430 d q hU hU' hq'
end Arithmetic.E.ValMvP
end
end

section -- P.M93672
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys
/-- 逐步推得条件 ArithCond_191。 -/ theorem hsSub_2 : ArithCond_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subA ((G : ℝ) * padicValInt ℓ u) (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ)) (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1]) (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoE _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 + (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) = (-s, 1) := by simp
    rw [ev, ← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) + T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl
end Arithmetic.E.ValMvP
end
end

section -- P.M56371
open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/
theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 清除分母后证明 W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N)。 -/ theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N) (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN
/-- 用多项式估计证明条件 idealMvPowerSeries_3。 -/ theorem submodHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) := (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 (APF.RMA.box ((N : ℝ≥0) • w) Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, negAddRevEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift) (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold contEqFderiv
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.E.ValMvP
end
end

section -- P.M08191
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
section appAux_7
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)
/-- 求出 T.limTop2 (a.app g S) (a.app g n) 的等价表达式。 -/ theorem appEq_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scaleC _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp]
  unfold CSys.comapNe
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]
/-- 用归纳法证明s.sup的归属条件。 -/ theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩
end appAux_7
/-- 证明 A.realize q S ∈ (A.pl q).T.C Unit。 -/ theorem grpOverMembership_4 (A : AGG) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1
/-- 求出 A.grpPrimes q (cardPos2 A g S) (g • n) 的等价表达式。 -/
theorem unfoldAppEqEq_2 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpPrimes q (cardPos2 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes cardPos2
  rw [← A.localAct_realize q g Unit S]
  exact appEq_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)
/-- 逐点验证左端表达式等于 A.scalarIm q y z。 -/ theorem scalarColumnImageEq_13 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (y z : A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  refine congrArg (fun f : ℝ → ℝ => ∫ c, f c) ?_
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a => grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]
/-- 改写后证明条件 PolydiscPointCounting。 -/ theorem unfoldAct : PolydiscPointCounting := by
  intro A d q g n
  refine ⟨fun S => unfoldAppEqEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z => scalarColumnImageEq_13 A q g y z⟩
  · unfold poly2
    rw [unfoldAppEqEq_2, cardPos2, d.act g S hS]
  · unfold logAux_2
    rw [d.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.E.ValMvP
end
end

section -- P.M71543
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 求出 T.subA φ (a.app g S) 的等价表达式。 -/ theorem appEq_62 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]
/-- 改写后证明左端表达式等于 AddNeTopLeAdd.relOver5 ℓ φ U U'。 -/ theorem cardPosEq_3 (A : AGG) (ℓ : Nat.Primes) (g : renamingGroup MAI) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (cardPos2 A g U) (cardPos2 A g U') = AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U').1.1
  have hW : (A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold CSys.subA
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 cardPos2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appEq_62 (A.localAct ℓ) g φ hU', (A.localAct ℓ).rel g _ hU _ hW]
/-- 改写后证明条件 SgEquivSubH。 -/ theorem unfoldBoundCond : SgEquivSubH := by
  intro A g m φ U U'
  unfold BdH.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosEq_3]
end Arithmetic.E.ValMvP
end
end

section -- P.M10183
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 用线性估计证明 boundCondPrimesLog A q S T 非负。 -/ theorem valueNonneg_120 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {S T : A.M.Sub Unit} (hS : A.StepGen S)
    (hT : A.StepGen T) : 0 ≤ boundCondPrimesLog A q S T := by
  have h : Real.log q * A.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ S T := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith
/-- 用线性估计证明条件 SiegelSetBounds。 -/ theorem valueNonnegDegBound : SiegelSetBounds := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := AGG.addBd86 q d hS hT n
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diffExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold poly2 boundCondPrimesLog BdH.primesLog_3
  linarith [hb', hdegAux]
end Arithmetic.E.ValMvP
end
end

section -- P.M35785
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
open modularCard
/-- 规定ι所需满足的全称条件。 -/ def RulesCondSubgroupElimCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCond ι Unit s k),
  RulesCond (subgroupElim_2 ι κ Unit n s k x)
/-- 规定对数所需满足的全称条件。 -/ def NumFieldMvPolyCond_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → TotalDegreeCoeffCond k Q J ρ →
  varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))
/-- 规定对数所需满足的全称条件。 -/
def NumFieldCardCond_5 : Prop := NumFieldMvPolyCond_24 → ConstantSizeCIntermediateField → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCond ι Unit s k),
    (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * constantSizeC k : ℕ) : ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCond k ((Q + 1) * constantSizeC k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → MaxSubgroupCond x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)
/-- 规定维特向量所需满足的全称条件。 -/ def NumFieldPrimeCond_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittVectorSubfieldCarrier p), q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) → (∀ v l, (q : WittVectorSubfieldCarrier p) ^ elimTraceEnd_3 (s := s) (k := k) n e pl v l *
      valuesAux (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[n - subgroupAux_11 ι κ Unit n s l]
        (σ (elimTraceEnd (s := s) (k := k) n y ρ pl v l))) ∧ ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M28650
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open MvPolynomial NumberField modularCard
namespace NumFieldMvPolyCond_24
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得 house (c : F) ≤ Real.exp (J / Q)。 -/ theorem houseLeExp_2 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * varLocalHeight c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : varLocalHeight c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (varLocalHeight c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1
/-- 改写后证明 house (n : F) = n。 -/ theorem houseEqN_2 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp
/-- 逐步推得 ρ.support.card ≤ (k + 1) ^ k。 -/ theorem supportLeTotalDegree {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤ (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι
end NumFieldMvPolyCond_24
open NumFieldMvPolyCond_24 in
/-- 利用单调性证明条件 NumFieldMvPolyCond_24。 -/ theorem leTransMulNonneg_2 : NumFieldMvPolyCond_24 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨hdegAux, hc⟩ := hS
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (modularCard.valueNonneg_7 _)) (hc 0)
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLeTotalDegree ρ hι hsum
  have hvAux : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) = ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) := house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [houseEqN_2]
          exact mul_le_mul (houseLeExp_2 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJA (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diffExp : varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤ Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold varLocalHeight
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2A : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNe7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2A
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNe7 toNNRealSubm, Real.log_mul n1 n2A, Real.log_pow, Real.log_pow, Real.log_exp] at diffExp
  have powBdA3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBdA3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Aux (sub_nonneg.2 lc), la, lb, lc]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M53985
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
namespace NumFieldPrimeCond_12
/-- 求出 q ^ D * ∏ i, x i ^ d i 的等价表达式。 -/ theorem prodEqSum_4 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) : q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]
/-- 改写后证明 (q : WittVectorSubfieldCarrier p) 的可逆性。 -/
theorem isUnitAux_11 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : IsUnit (q : WittVectorSubfieldCarrier p) := by
  have : CharP (ResGeo.PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : WittVectorSubfieldCarrier p).coeff 0 = (q : ResGeo.PFC p) := map_natCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (ResGeo.PFC p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)
/-- 用归纳法证明维特向量的等式。 -/ theorem wittVectorFrobenius_4 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : WittVectorSubfieldCarrier p) :
    (q : WittVectorSubfieldCarrier p) ^ a * (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[m] ((q : WittVectorSubfieldCarrier p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_pow, map_natCast]
/-- 改写后证明 eval z (MvPolynomial.map σ P) = 0。 -/ theorem evalIff_16 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (hq : IsUnit (q : WittVectorSubfieldCarrier p)) (hq0Aux : (q : F) ≠ 0) (y : ι → 𝓞 F) (e : ι → ℕ)
    (z : ι → WittVectorSubfieldCarrier p) (P : MvPolynomial ι (𝓞 F)) (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i := fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with den12
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d * ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with hXEq_2
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), prodEqSum_4 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i := fun i => mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : WittVectorSubfieldCarrier p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, hXEq_2, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : WittVectorSubfieldCarrier p) ^ D), prodEqSum_4 (q : WittVectorSubfieldCarrier p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ
/-- 改写后证明左端表达式等于 σ (eval (fun m => (g m : R)) P)。 -/
theorem evalEq_240 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ) (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm
end NumFieldPrimeCond_12
open NumFieldPrimeCond_12 in
/-- 分情况证明条件 NumFieldPrimeCond_12。 -/ theorem castNeZeroNeZero : NumFieldPrimeCond_12 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => evalIff_16 σ q (isUnitAux_11 hq hpq) hq0Aux y e z (ρ c) (hρ c) hz⟩
  rw [valuesAux, Pt.valBd3, wittVectorFrobenius_4]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
    · exact hz _
    · simp only [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
      split_ifs
      · exact hz m
      · simp
    · simp [elimTraceEnd_2, elimTraceEnd, elimTraceEnd_3]
  · simp only [elimTraceEnd_3, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [elimTraceEnd_2, elimTraceEnd, apply_ite σ, -eval_map, evalEq_240]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

section -- P.M98542
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open NumberField.mixedEmbedding
open scoped nonZeroDivisors
namespace ArithFlatCond_4
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 w x ≤ house x。 -/ theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding
/-- 改写后证明 house x ≤ B。 -/ theorem houseLeB (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 给出 house (x : F) 的上界。 -/ theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _
/-- 改写后证明对数的等式。 -/ theorem logEqInfinitePlace_5 (x : F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
  · exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  · intro w _
    exact pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
/-- 求出 (finrank ℚ F : ℝ) * logNorm x 的等价表达式。 -/ theorem finrankEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    (finrank ℚ F : ℝ) * logNorm x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast]
  rw [← FpDual.Data.NumFieldNormFinrankCond.logEqFinrank x hx, e, logEqInfinitePlace_5 _ hx']
/-- 改写后证明对数的比较关系。 -/ theorem logNonneg_14 (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  rw [← finrankEqInfinitePlace x hx]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm Arithmetic.intHt
  exact mul_nonneg hd.le (div_nonneg (Real.log_nonneg (le_max_left _ _)) hd.le)
/-- 改写后证明 ∏ w, a w ^ w.mult ≤ ∏ w, b w ^ w.mult。 -/ theorem multBound_6 (a b : InfinitePlace F → ℝ) (ha : ∀ w, 0 < a w) (hb : ∀ w, 0 < b w)
    (h : ∑ w, (w.mult : ℝ) * Real.log (a w) ≤ ∑ w, (w.mult : ℝ) * Real.log (b w)) : ∏ w, a w ^ w.mult ≤ ∏ w, b w ^ w.mult := by
  have e : ∀ c : InfinitePlace F → ℝ, (∀ w, 0 < c w) → ∏ w, c w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (c w)) := by
    intro c hc
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ => by rw [← Real.log_pow, Real.exp_log (pow_pos (hc w) _)]
  rw [e a ha, e b hb]
  exact Real.exp_le_exp.mpr h
end ArithFlatCond_4
set_option maxHeartbeats 1000000 in
open ArithFlatCond_4 in
/-- 分情况证明条件 ArithFlatCond_4。 -/ theorem finrankFinrankPos_29 : ArithFlatCond_4 := by
  intro hcov F _ _ ι κ Φ Ψ _ n k c Δ hΦ hΔ finsuppSingle_53 hOrderBd
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hIteratedPreimageMembership : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = finrank ℚ F * a := fun a => by
    rw [← Finset.sum_mul, hmult]
  have hSumLeN : ∀ a b : InfinitePlace F → ℝ, (∀ w, a w ≤ b w) → ∑ w, (w.mult : ℝ) * a w ≤ ∑ w, (w.mult : ℝ) * b w := fun a b h =>
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (Nat.cast_nonneg _)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hk1Aux : (1 : ℝ) ≤ k := by
    have : 0 < Fintype.card Φ := Fintype.card_pos_iff.mpr ⟨c.inf w₀⟩
    exact_mod_cast this.trans_le hΦ
  have hcard : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  have hValuePos_26 : 0 < c.θ := by linarith
  have hE : (c.E : ℝ) ≤ k := by exact_mod_cast c.size.2.1
  have hlam : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast (c.lead f).1.2.2.2
  have hK2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have subgroupAux_124 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have hPowEqMulLeMulOfNonnegRight_14 : (c.E : ℝ) * c.θ ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_right (hE.trans subgroupAux_124) hValuePos_26.le
  have hPowEqMulLeMulOfNonnegRight_17 : (k : ℝ) ^ 2 * c.θ ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_right hK2 hValuePos_26.le
  have hPowEqLeMulOfOneLeLeft_9 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left hValuePos_26.le (hk1Aux.trans subgroupAux_124)
  have hAlgebraMapEqBy_15 : 40 * (k : ℝ) ≤ (k : ℝ) ^ 3 * c.θ := by nlinarith
  have hValueNonneg_23 : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have hAevalDistinct_34 : ∀ f, ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≠ 0 := fun f => by exact_mod_cast hValueNonneg_23 f
  have hLtOfLtOfLeEq_4 : ∀ f (w : InfinitePlace F), 0 < w ((aeval c.z (c.Λ f) : 𝓞 F) : F) := fun f w =>
    InfinitePlace.pos_iff.mpr (hAevalDistinct_34 f)
  have hMulBound_48 : ∀ f (w : InfinitePlace F), w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (c.lam f * c.θ) :=
    fun f w => (houseBound w _).trans ((houseLeExp _).trans (Real.exp_le_exp.mpr (c.lead f).2.2))
  have hLogEq_358 : ∀ f (w : InfinitePlace F), Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) ≤ c.lam f * c.θ :=
    fun f w => (Real.log_le_iff_le_exp (hLtOfLtOfLeEq_4 f w)).mpr (hMulBound_48 f w)
  have hV : ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| ≤ finrank ℚ F * ((k : ℝ) ^ 3 * c.θ) := by
    have h1 := c.bounded
    have h2 : 0 ≤ ∑ v ∈ c.S, (c.up v : ℝ) * eNNRealLeMetric v := Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) (by unfold eNNRealLeMetric; exact Real.log_natCast_nonneg _)
    push_cast at h1 ⊢
    linarith
  obtain ⟨X, hX⟩ : ∃ X : InfinitePlace F → ℝ, ∀ w, X w = (10 * (k : ℝ) ^ 3 - c.E) * c.θ + c.V w :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Φ → InfinitePlace F → ℝ, ∀ f w, s f w = min (X w - Real.log (8 * k) -
      Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Φ → InfinitePlace F → ℝ, ∀ f w, t f w = if c.inf w = f then
      3 / 4 * Real.exp (X w) / w ((aeval c.z (c.Λ f) : 𝓞 F) : F) else 0 := ⟨_, fun _ _ => rfl⟩
  have ht0Aux : ∀ f w, 0 ≤ t f w := fun f w => by
    rw [ht]
    split_ifs
    · exact div_nonneg (by positivity) (hLtOfLtOfLeEq_4 f w).le
    · exact le_rfl
  have hMulEq_507 : 0 < 8 * (k : ℝ) := by linarith
  have hLogEqLogLeSubOneOfPos_14 : Real.log (8 * k) ≤ 8 * k := (Real.log_le_sub_one_of_pos hMulEq_507).trans (by linarith)
  have hLogEqLogNonneg_123 : 0 ≤ Real.log (8 * k) := Real.log_nonneg (by linarith)
  have hExpEqBy_107 : ∀ f w, Real.exp (s f w) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (X w) / (8 * k) := by
    intro f w
    have hL := hLtOfLtOfLeEq_4 f w
    have h1 : Real.exp (s f w) ≤ Real.exp (X w - Real.log (8 * k) - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) :=
      Real.exp_le_exp.mpr ((hs f w).le.trans (min_le_left _ _))
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hMulEq_507, Real.exp_log hL] at h1
    calc Real.exp (s f w) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F)
        ≤ Real.exp (X w) / (8 * k) / w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) := mul_le_mul_of_nonneg_right h1 hL.le
      _ = Real.exp (X w) / (8 * k) := div_mul_cancel₀ _ hL.ne'
  have hsB : ∀ f w, Real.exp (s f w) ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) := fun f w =>
    Real.exp_le_exp.mpr ((hs f w).le.trans (min_le_right _ _))
  have hLogLeS : ∀ f, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp (s f w) / finrankExp F) := by
    intro f
    have hA : ∀ w : InfinitePlace F, Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) ≤ varLocalHeight Δ + (k : ℝ) ^ 3 * c.θ := by
      intro w
      have hValuePos_39 : 0 < w (Δ : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hΔ)
      have hprodA : 0 < ∏ g, w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := Finset.prod_pos fun g _ => hLtOfLtOfLeEq_4 g w
      have e : w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) = w (Δ : F) * ∏ g, w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := by
        push_cast
        rw [map_mul, map_prod]
      rw [e, Real.log_mul hValuePos_39.ne' hprodA.ne', Real.log_prod (fun g _ => (hLtOfLtOfLeEq_4 g w).ne')]
      have h1 : Real.log (w (Δ : F)) ≤ varLocalHeight Δ := (Real.log_le_iff_le_exp hValuePos_39).mpr ((houseBound w _).trans (houseLeExp Δ))
      have h2 : ∑ g, Real.log (w ((aeval c.z (c.Λ g) : 𝓞 F) : F)) ≤ (k : ℝ) ^ 3 * c.θ := by
        calc ∑ g, Real.log (w ((aeval c.z (c.Λ g) : 𝓞 F) : F)) ≤ ∑ _g : Φ, (k : ℝ) ^ 2 * c.θ :=
              Finset.sum_le_sum fun g _ => (hLogEq_358 g w).trans (mul_le_mul_of_nonneg_right (hlam g) hValuePos_26.le)
          _ = Fintype.card Φ * ((k : ℝ) ^ 2 * c.θ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ k * ((k : ℝ) ^ 2 * c.θ) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (k : ℝ) ^ 3 * c.θ := by ring
      linarith
    have hB : ∀ w : InfinitePlace F, (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) - |c.V w| -
        Real.log (finrankExp F) ≤ Real.log (Real.exp (s f w) / finrankExp F) := by
      intro w
      rw [Real.log_div (Real.exp_pos _).ne' hμ.ne', Real.log_exp, hs]
      have h1 := hLogEq_358 f w
      have h4 : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (hlam f) hValuePos_26.le
      have h3 := neg_abs_le (c.V w)
      have h5 := abs_nonneg (c.V w)
      apply sub_le_sub_right
      rw [hX]
      refine le_min ?_ ?_ <;> nlinarith
    have hLogEq_23 : Real.log (finrankExp F) ≤ Real.log (3 * finrankExp F) := Real.log_le_log hμ (by linarith)
    have key : varLocalHeight Δ + (k : ℝ) ^ 3 * c.θ + (k : ℝ) ^ 3 * c.θ ≤
        (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) - Real.log (finrankExp F) := by
      nlinarith
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (varLocalHeight Δ + (k : ℝ) ^ 3 * c.θ) := hSumLeN _ _ hA
      _ = finrank ℚ F * (varLocalHeight Δ + (k : ℝ) ^ 3 * c.θ) := hIteratedPreimageMembership _
      _ ≤ finrank ℚ F * ((10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) -
            Real.log (finrankExp F)) - ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| := by
          linarith [mul_le_mul_of_nonneg_left key hd.le]
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * ((10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * c.θ - Real.log (8 * k) - |c.V w| - Real.log (finrankExp F)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, hIteratedPreimageMembership]
          ring
      _ ≤ _ := hSumLeN _ _ hB
  have hRangeEqNatDegree : ∀ f, ∃ y : 𝓞 F, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y ∧ ∀ w : InfinitePlace F, |w (y : F) - t f w| ≤ Real.exp (s f w) := by
    intro f
    have hP0 : Δ * ∏ g, aeval c.z (c.Λ g) ≠ 0 := mul_ne_zero hΔ (Finset.prod_ne_zero_iff.mpr fun g _ => hValueNonneg_23 g)
    have overAux_24 : (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) ≠ 0 := by exact_mod_cast hP0
    have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F) ≠ 0 :=
      fun h => overAux_24 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)
    have hN : ∀ w : InfinitePlace F, 0 < Real.exp (s f w) / finrankExp F := fun w =>
      div_pos (Real.exp_pos _) hμ
    have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰
        (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, (Real.exp (s f w) / finrankExp F) ^ w.mult := by
      rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm]
      exact multBound_6 _ _ (fun w => InfinitePlace.pos_iff.mpr overAux_24) hN (hLogLeS f)
    obtain ⟨u, hu, aevalAux_80⟩ := hcov F (FractionalIdeal.spanSingleton (𝓞 F)⁰
      (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)) (fun w => Real.exp (s f w) / finrankExp F) hI hN hnorm
      (mixedSpaceOfRealSpace (t f))
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
    refine ⟨a * (Δ * ∏ g, aeval c.z (c.Λ g)), dvd_mul_left _ _, fun w => ?_⟩
    have hx : normAtPlace w (mixedSpaceOfRealSpace (t f)) = t f w := normAtPlace_mixedSpaceOfRealSpace (ht0Aux f w)
    have hu' : normAtPlace w (mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))) = w (((a * (Δ * ∏ g, aeval c.z (c.Λ g)) : 𝓞 F)) : F) := by
      rw [normAtPlace_apply, Algebra.smul_def]
      push_cast
      rfl
    have h1 := normAtPlace_add_le w
      (mixedSpaceOfRealSpace (t f) - mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)))
      (mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F)))
    have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (t f))
      (-(mixedSpaceOfRealSpace (t f) - mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))))
    rw [sub_add_cancel, hx, hu'] at h1
    rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
    have h3 : normAtPlace w (mixedSpaceOfRealSpace (t f) - mixedEmbedding F (a • (((Δ * ∏ g, aeval c.z (c.Λ g) : 𝓞 F)) : F))) ≤ Real.exp (s f w) := by
      calc _ ≤ finrankExp F * (Real.exp (s f w) / finrankExp F) := aevalAux_80 w
        _ = Real.exp (s f w) := by field_simp
    rw [abs_le]
    constructor <;> linarith
  choose y mixedSpaceOfRealSpaceAux mixedSpaceOfRealSpaceAux_2 using hRangeEqNatDegree
  have hF1Aux : ∀ f w, |w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) -
      (if c.inf w = f then 3 / 4 * Real.exp (X w) else 0)| ≤ Real.exp (X w) / (8 * k) := by
    intro f w
    have hL := hLtOfLtOfLeEq_4 f w
    have hL' := hL.ne'
    have e : (if c.inf w = f then 3 / 4 * Real.exp (X w) else 0) = t f w * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) := by
      rw [ht]
      split_ifs
      · field_simp
      · simp
    rw [e, ← sub_mul, abs_mul, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_right (mixedSpaceOfRealSpaceAux_2 f w) hL.le).trans (hExpEqBy_107 f w)
  have frameCond_2 : ∀ w : InfinitePlace F, 5 / 8 * Real.exp (X w) ≤ w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) ∧
      w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) ≤ 7 / 8 * Real.exp (X w) := by
    intro w
    have hnm : ∀ x : F, ‖w.embedding x‖ = w x := fun x => InfinitePlace.norm_embedding_eq w x
    have hsum : w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) = ‖∑ f, w.embedding ((y f : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ f) : 𝓞 F) : F)‖ := by
      rw [← hnm]
      push_cast
      simp only [map_sum, map_mul]
    have hT : ∀ g, ‖w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ =
        w ((y g : 𝓞 F) : F) * w ((aeval c.z (c.Λ g) : 𝓞 F) : F) := fun g => by rw [norm_mul, hnm, hnm]
    have hoff : ∀ g ∈ Finset.univ.erase (c.inf w), ‖w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ ≤ Real.exp (X w) / (8 * k) := by
      intro g hg
      have hNeA : c.inf w ≠ g := (Finset.ne_of_mem_erase hg).symm
      have := hF1Aux g w
      rw [if_neg hNeA, sub_zero, abs_of_nonneg (by positivity)] at this
      rw [hT]
      exact this
    have hrestA : ‖∑ g ∈ Finset.univ.erase (c.inf w), w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F)‖ ≤
          ((Finset.univ.erase (c.inf w)).card : ℝ) * (Real.exp (X w) / (8 * k)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hoff).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hcardA : ((Finset.univ.erase (c.inf w)).card : ℝ) + 1 ≤ k := by
      have h1 := Finset.card_erase_add_one (Finset.mem_univ (c.inf w))
      rw [Finset.card_univ] at h1
      have h2 : (Finset.univ.erase (c.inf w)).card + 1 ≤ k := h1 ▸ hΦ
      exact_mod_cast h2
    have hinAux := hF1Aux (c.inf w) w
    rw [if_pos rfl, ← hT, abs_le] at hinAux
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun g => w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
      (Finset.mem_univ (c.inf w)))
    have hr : (((Finset.univ.erase (c.inf w)).card : ℝ) + 1) * (Real.exp (X w) / (8 * k)) ≤ Real.exp (X w) / 8 := by
      calc (((Finset.univ.erase (c.inf w)).card : ℝ) + 1) * (Real.exp (X w) / (8 * k))
          ≤ k * (Real.exp (X w) / (8 * k)) := mul_le_mul_of_nonneg_right hcardA (by positivity)
        _ = Real.exp (X w) / 8 := by field_simp
    rw [hsum, ← hsplit]
    have ha := norm_add_le (w.embedding ((y (c.inf w) : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ (c.inf w)) : 𝓞 F) : F))
      (∑ g ∈ Finset.univ.erase (c.inf w), w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
    have hb := norm_sub_le (w.embedding ((y (c.inf w) : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ (c.inf w)) : 𝓞 F) : F) + ∑ g ∈ Finset.univ.erase (c.inf w),
        w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
      (∑ g ∈ Finset.univ.erase (c.inf w), w.embedding ((y g : 𝓞 F) : F) * w.embedding ((aeval c.z (c.Λ g) : 𝓞 F) : F))
    rw [add_sub_cancel_right] at hb
    constructor <;> linarith
  have hInfinitePlace_5 : ∀ (w : InfinitePlace F) (x : F), 0 ≤ w x := fun w x => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_nonneg _
  have hInfEq_2 : ∀ f (w : InfinitePlace F), c.inf w = f → w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) ≤ Real.exp (X w) := by
    intro f w hclAux
    have h1 := hF1Aux f w
    rw [if_pos hclAux, abs_le] at h1
    have h2 : Real.exp (X w) / (8 * k) ≤ Real.exp (X w) / 8 := by
      rw [div_le_div_iff₀ hMulEq_507 (by norm_num)]
      nlinarith [Real.exp_pos (X w)]
    linarith [Real.exp_pos (X w)]
  have hFinSuccEquivEqBy : ∀ f (w : InfinitePlace F), c.inf w ≠ f → w ((y f : 𝓞 F) : F) ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) := by
    intro f w hclAux
    have h1 := mixedSpaceOfRealSpaceAux_2 f w
    rw [ht, if_neg hclAux, sub_zero, abs_of_nonneg (hInfinitePlace_5 _ _)] at h1
    exact h1.trans (hsB f w)
  have hFrame4 : (∑ f, y f * aeval c.z (c.Λ f)) ≠ 0 := by
    intro h
    have h1 := (frameCond_2 w₀).1
    rw [h] at h1
    have h0 : w₀ (((0 : 𝓞 F)) : F) = 0 := by simp
    linarith [Real.exp_pos (X w₀)]
  have hLogBound_55 : ∀ w : InfinitePlace F, X w - Real.log 2 ≤ Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ∧
      Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ≤ X w := by
    intro w
    obtain ⟨h1, h2⟩ := frameCond_2 w
    have he := Real.exp_pos (X w)
    have hpos : 0 < w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F) := by linarith
    constructor
    · rw [Real.le_log_iff_exp_le hpos, Real.exp_sub, Real.exp_log two_pos]
      linarith
    · rw [Real.log_le_iff_le_exp hpos]
      linarith
  have hSumBound_6 : ∑ w : InfinitePlace F, (w.mult : ℝ) * X w =
      finrank ℚ F * ((10 * (k : ℝ) ^ 3 - c.E) * c.θ) + ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w := by
    simp only [hX, mul_add, Finset.sum_add_distrib, hIteratedPreimageMembership]
  have hInfinitePlaceEq_6 : ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| := hSumLeN _ _ fun w => le_abs_self _
  have hLog3 : Real.log 2 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hdl := finrankEqInfinitePlace _ hFrame4
  have hFinrankEqMulNonneg : 0 ≤ (finrank ℚ F : ℝ) * ((c.E : ℝ) * c.θ) := mul_nonneg hd.le (mul_nonneg (Nat.cast_nonneg _) hValuePos_26.le)
  have hupAux : logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * (k : ℝ) ^ 3 * c.θ := by
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * X w := hSumLeN _ _ fun w => (hLogBound_55 w).2
    have h2 : (finrank ℚ F : ℝ) * logNorm (∑ f, y f * aeval c.z (c.Λ f)) ≤ finrank ℚ F * (12 * (k : ℝ) ^ 3 * c.θ) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hd
  have hlowAux : (finrank ℚ F : ℝ) * ((10 * (k : ℝ) ^ 3 - c.E) * c.θ - 2) + ∑ w : InfinitePlace F, (w.mult : ℝ) * c.V w ≤
      finrank ℚ F * logNorm (∑ f, y f * aeval c.z (c.Λ f)) := by
    rw [hdl]
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (X w - Real.log 2) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (((∑ f, y f * aeval c.z (c.Λ f) : 𝓞 F)) : F)) := hSumLeN _ _ fun w => (hLogBound_55 w).1
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (X w - Real.log 2) = ∑ w : InfinitePlace F, (w.mult : ℝ) * X w - finrank ℚ F * Real.log 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hIteratedPreimageMembership]
    have h3 := mul_le_mul_of_nonneg_left hLog3 hd.le
    linarith
  have htermA : ∀ f, ∀ ψ ∈ c.use f, varLocalHeight (y f * aeval c.z (c.μ f ψ)) ≤ (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ := by
    intro f ψ hψ
    have hT0Aux : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ := by
      have h1 := mul_le_mul_of_nonneg_right (hlam f) hValuePos_26.le
      have h2 := mul_nonneg (Nat.cast_nonneg (c.mu f ψ) : (0 : ℝ) ≤ c.mu f ψ) hValuePos_26.le
      nlinarith
    have formHeightAux_9 : ∀ w : InfinitePlace F, w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) ≤ Real.exp (c.mu f ψ * c.θ) :=
      fun w => (houseBound w _).trans ((houseLeExp _).trans (Real.exp_le_exp.mpr (c.term f ψ hψ).2))
    have hw : ∀ w : InfinitePlace F, w (((y f * aeval c.z (c.μ f ψ) : 𝓞 F)) : F) ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) := by
      intro w
      have e : w (((y f * aeval c.z (c.μ f ψ) : 𝓞 F)) : F) = w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) := by
        push_cast
        rw [map_mul]
      rw [e]
      by_cases hclAux : c.inf w = f
      · have hψ' : ψ ∈ c.use (c.inf w) := by rw [hclAux]; exact hψ
        have hinf := c.infinite w ψ hψ'
        rw [hclAux] at hinf
        have hy := hInfEq_2 f w hclAux
        have eT : Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) =
            Real.exp (X w) * Real.exp (c.mu f ψ * c.θ) / Real.exp (c.V w + c.lam f * c.θ) := by
          rw [← Real.exp_add, ← Real.exp_sub, hX]
          congr 1
          ring
        rw [eT, le_div_iff₀ (Real.exp_pos _)]
        calc w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) * Real.exp (c.V w + c.lam f * c.θ)
            = w ((y f : 𝓞 F) : F) * (w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F) * Real.exp (c.V w + c.lam f * c.θ)) := by
              ring
          _ ≤ w ((y f : 𝓞 F) : F) * (w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * Real.exp (c.mu f ψ * c.θ)) := mul_le_mul_of_nonneg_left hinf (hInfinitePlace_5 _ _)
          _ = w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.Λ f) : 𝓞 F) : F) * Real.exp (c.mu f ψ * c.θ) := by ring
          _ ≤ Real.exp (X w) * Real.exp (c.mu f ψ * c.θ) := mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      · calc w ((y f : 𝓞 F) : F) * w ((aeval c.z (c.μ f ψ) : 𝓞 F) : F)
            ≤ Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ) * Real.exp (c.mu f ψ * c.θ) :=
              mul_le_mul (hFinSuccEquivEqBy f w hclAux) (formHeightAux_9 w) (hInfinitePlace_5 _ _) (Real.exp_pos _).le
          _ = Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) := by
              rw [← Real.exp_add]
              congr 1
              ring
    unfold varLocalHeight
    rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
    exact max_le (Real.one_le_exp hT0Aux) (houseLeB _ _ (Real.exp_pos _).le hw)
  have spanUniv_33 : ∀ f, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((y f : 𝓞 F) : F)) ≤ finrank ℚ F * (12 * (k : ℝ) ^ 3 * c.θ) := by
    intro f
    have hPowEq_523 : 0 ≤ (k : ℝ) ^ 3 * c.θ := by positivity
    have hptAux : ∀ w : InfinitePlace F, Real.posLog (w ((y f : 𝓞 F) : F)) ≤
        10 * (k : ℝ) ^ 3 * c.θ + |c.V w| + Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
      intro w
      have hL := hLtOfLtOfLeEq_4 f w
      have hPosLogNonnegEq := Real.posLog_nonneg (x := (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹)
      have hAbsNonnegEq_14 := abs_nonneg (c.V w)
      by_cases hclAux : c.inf w = f
      · have h1 : w ((y f : 𝓞 F) : F) ≤ Real.exp (X w) * (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hL]
          exact hInfEq_2 f w hclAux
        have h2 := Real.posLog_le_posLog (by linarith [hInfinitePlace_5 w ((y f : 𝓞 F) : F)]) h1
        have h3 := Real.posLog_mul (x := Real.exp (X w)) (y := (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹)
        have h4 : Real.posLog (Real.exp (X w)) ≤ 10 * (k : ℝ) ^ 3 * c.θ + |c.V w| := by
          rw [Real.posLog_apply, Real.log_exp, hX]
          refine max_le (by positivity) ?_
          have := le_abs_self (c.V w)
          have := mul_nonneg (Nat.cast_nonneg (c.E) : (0 : ℝ) ≤ c.E) hValuePos_26.le
          linarith
        linarith
      · have h1 := Real.posLog_le_posLog (by linarith [hInfinitePlace_5 w ((y f : 𝓞 F) : F)]) (hFinSuccEquivEqBy f w hclAux)
        have h4 : Real.posLog (Real.exp ((10 * (k : ℝ) ^ 3 - c.E - c.lam f) * c.θ)) ≤ 10 * (k : ℝ) ^ 3 * c.θ := by
          rw [Real.posLog_apply, Real.log_exp]
          refine max_le (by positivity) ?_
          have := mul_nonneg (Nat.cast_nonneg (c.lam f) : (0 : ℝ) ≤ c.lam f) hValuePos_26.le
          have := mul_nonneg (Nat.cast_nonneg (c.E) : (0 : ℝ) ≤ c.E) hValuePos_26.le
          linarith
        linarith
    have hinv : ∀ w : InfinitePlace F, Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ ≤ (k : ℝ) ^ 2 * c.θ - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) := by
      intro w
      have h1 := Real.posLog_sub_posLog_inv (x := w ((aeval c.z (c.Λ f) : 𝓞 F) : F))
      have h2 : Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) ≤ (k : ℝ) ^ 2 * c.θ := by
        rw [Real.posLog_apply]
        refine max_le (by positivity) ((hLogEq_358 f w).trans (mul_le_mul_of_nonneg_right (hlam f) hValuePos_26.le))
      linarith
    have hslAux := logNonneg_14 _ (hValueNonneg_23 f)
    have hs1 := hSumLeN _ _ hptAux
    have hs2Aux := hSumLeN _ _ hinv
    have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (10 * (k : ℝ) ^ 3 * c.θ + |c.V w| + Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹) =
        finrank ℚ F * (10 * (k : ℝ) ^ 3 * c.θ) + ∑ w : InfinitePlace F, (w.mult : ℝ) * |c.V w| +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))⁻¹ := by
      simp only [mul_add, Finset.sum_add_distrib, hIteratedPreimageMembership]
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((k : ℝ) ^ 2 * c.θ - Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F))) =
        finrank ℚ F * ((k : ℝ) ^ 2 * c.θ) - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((aeval c.z (c.Λ f) : 𝓞 F) : F)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hIteratedPreimageMembership]
    have h3 := mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegRight_17 hd.le
    nlinarith
  refine ⟨y, mixedSpaceOfRealSpaceAux, ?_, ?_, hFrame4, ?_, ?_⟩
  · intro f ψ hψ
    have := htermA f ψ hψ
    push_cast
    exact this
  · intro f
    have := spanUniv_33 f
    push_cast
    exact this
  · have := hupAux
    push_cast
    exact this
  · have := hlowAux
    push_cast
    exact this
end Arithmetic.Flat
end
end

section -- P.M69339
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module
namespace ArithFlatCond
/-- 要求 |P.coeff m| ≤ b。 -/ def CoeffSubmodDepCond {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b
variable {σ τ : Type}
/-- 分情况证明关于多元多项式的断言。 -/ theorem mvPolyAux_635 (s : σ) : CoeffSubmodDepCond (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp
/-- 逐步推得 CoeffSubmodDepCond P c。 -/
theorem CoeffSubmodDepCond.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : CoeffSubmodDepCond P b) (hbc : b ≤ c) : CoeffSubmodDepCond P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)
/-- 逐步推得 CoeffSubmodDepCond (P + Q) (b + c)。 -/
theorem CoeffSubmodDepCond.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : CoeffSubmodDepCond P b) (hQ : CoeffSubmodDepCond Q c) :
    CoeffSubmodDepCond (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))
/-- 逐步推得 CoeffSubmodDepCond (P - Q) (b + c)。 -/
theorem CoeffSubmodDepCond.midFldGt {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : CoeffSubmodDepCond P b) (hQ : CoeffSubmodDepCond Q c) :
    CoeffSubmodDepCond (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))
/-- 分情况证明 CoeffSubmodDepCond (X s * P) b。 -/
theorem CoeffSubmodDepCond.genMvPoly {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : CoeffSubmodDepCond P b) : CoeffSubmodDepCond (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp
/-- 逐步推得基数的归属条件。 -/ theorem CoeffSubmodDepCond.mprA {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, CoeffSubmodDepCond (P i) b) :
    CoeffSubmodDepCond (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp
/-- 用反证法证明 CoeffSubmodDepCond (rename f P) b。 -/
theorem CoeffSubmodDepCond.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : CoeffSubmodDepCond P b) :
    CoeffSubmodDepCond (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp
/-- 分情况证明关于有限类型的基数的断言。 -/ theorem useCard {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, CoeffSubmodDepCond (ρ i) (2 ^ k))
    (hΛ : ∀ f, CoeffSubmodDepCond (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, CoeffSubmodDepCond (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : CoeffSubmodDepCond (mvPolyExt ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [mvPolyExt]
    have hs : ∀ b : Bool, CoeffSubmodDepCond (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      CoeffSubmodDepCond.mprA _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).genMvPoly _
    refine ((((hs false).genMvPoly _).midFldGt ((mvPolyAux_635 _).genMvPoly _)).midFldGt (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [mvPolyExt]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((mvPolyAux_635 _).add (((mvPolyAux_635 _).genMvPoly _).genMvPoly _)).midFldGt
          (((hμ f ψ hψ).rename Sum.inl_injective).genMvPoly _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [mvPolyExt]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).genMvPoly _).midFldGt ((mvPolyAux_635 _).genMvPoly _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
/-- 逐步推得 (X s * P).totalDegree ≤ d + 1。 -/ theorem totalDegreeLeAdd_12 {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 := (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
/-- 给出 (mvPolyExt ρ Λ μ use j).totalDegree 的上界。 -/ theorem useLeAdd {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (mvPolyExt ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have hEval4 : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have ec2 : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    totalDegreeLeAdd_12 s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (hEval4 _ (hρ i)).trans (by omega)
  · simp only [mvPolyExt]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => totalDegreeLeAdd_12 _ (hEval4 _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegreeLeAdd_12 _ (hs false)).trans (by omega)
    · exact (ec2 _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [mvPolyExt]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (totalDegreeLeAdd_12 _ (ec2 _ _)).trans (by omega)
        · exact (totalDegreeLeAdd_12 _ (hEval4 _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [mvPolyExt]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (totalDegreeLeAdd_12 _ (hEval4 _ (hμ f ψ hψ))).trans (by omega)
        · exact (ec2 _ _).trans (by omega)
      · simp
/-- 改写后证明 Arithmetic.intHt c ≤ Real.log b。 -/ theorem logBound_84 {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : Arithmetic.intHt c ≤ Real.log b := by
  unfold Arithmetic.intHt
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h
/-- 给出 Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) 的上界。 -/ theorem logLeMul_14 (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
/-- 逐步推得 Real.log q ≤ θ 等条件。 -/ theorem logBound_222 (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * arithmeticFlat_2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (real60 : (q : ℝ) ≤ 2 * ((arithmeticFlat_2 k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ arithmeticFlat_2 k * θ := by
  set K : ℝ := ((arithmeticFlat_2 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, arithmeticFlat_2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hCoeffNormEqMulPos : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hIcoMem : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have hValuePos_26 : 0 ≤ θ := le_trans (sq_nonneg _) hIcoMem
  have hr2Aux : r ^ 2 = θ := Real.sq_sqrt hValuePos_26
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le hIcoMem
  have hr0 : 0 < r := by linarith
  have hIsIntegralEqTowerTop : K * θ ≤ r ^ 3 := by rw [← hr2Aux]; nlinarith
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have diffExp : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log hq0Aux real60
    have hMulEqLtOfLtOfLe_3 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left hIcoMem (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log hMulEqLtOfLtOfLe_3 hIsIntegralEqTowerTop
    rw [Real.log_pow] at e2
    have e3A := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have ltTransPolyEqLt : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hk3 : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left diffExp (by positivity)) hQ
    have negYAux : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have hMulEq_147 : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right hk3 hMulEq_147
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left negYAux (by positivity)
      _ = K * θ := by rw [← hr2Aux]; ring
end ArithFlatCond
end Arithmetic.Flat
end
end

section -- P.M73475
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
set_option maxHeartbeats 1600000 in
/-- 分情况证明条件 ArithFlatCond。 -/ theorem cardHlocNoeth : ArithFlatCond := by
  intro useAux_2 sumElimAux_5 inverseAux_4 useAux_3 E n a B hn ha placeCarrier_2
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak hM0Aux useAux_6 hθ
  have hk3 : 3 ≤ k := ha.trans hak
  have hHouseEq_2 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := useAux_2 F ι κ Φ Ψ n k c hn hHouseEq_2
  have hlocNoeth := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F
  obtain ⟨hValueNonneg_26, hU0Aux, hUse_10, hFrame4⟩ := H.ne
  obtain ⟨-, hSizeEq_6, hLogEq_56, hLogEq_25, hSmall_10⟩ := H.small
  obtain ⟨-, hNormFinrankEqSmall⟩ := H.place
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hk1Aux : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkkImpl : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk2Aux : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowLeT_2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqLeSelfPow_74 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hPowEqPowLePowRight_182 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_122 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := arithmeticFlat_2 k with hk'
  have hHkEq : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', arithmeticFlat_2]
  have hLenEq : (81000 : ℝ) ≤ k' := by rw [hHkEq]; nlinarith
  have hValuePos_46 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with hJA
  have hIdealEqBy : 0 < J := mul_pos hValuePos_46 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ hIdealEqBy.ne'
  have ht' : t = 1 / k' := by rw [ht, hJA]; field_simp
  have ht0Aux : 0 ≤ t := by rw [ht']; positivity
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg hd1Aux])
  have evalAeval_8 : ((arithmeticFlat B k : ℕ) : ℝ) ≤ c.θ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have castAux_95 : B k' ≤ arithmeticFlat B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast hValuePos_46))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have hMulNeg : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast castAux_95) evalAeval_8
  have hLogEq_237 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (arithmeticFlat B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E := mul_le_mul_of_nonneg_right (by exact_mod_cast castAux_95) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [hJA]; nlinarith
  have hMulLeJ : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have hcKAux : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', arithmeticFlat_2]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have naturalInequalityAt_7 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', arithmeticFlat_2]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = subgroupAux_7 at *
    generalize k ^ 4 = IntermediateFieldSubgroupEquiv at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have hfsImpl : logFinrank_4 n F ≤ c.θ := c.size.1
  have hLogFinrankEq_6 : 4 * logFinrank_4 n F ≤ J := by rw [hJA]; nlinarith
  have hq4 : logFinrank_4 n F ≤ 1 / 4 * J := by linarith
  have hMulEqHt : t * k' = 1 := by rw [ht']; field_simp
  have mulEq_19 : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx ht0Aux]
  have idealMembershipAddBound : t ≤ 1 / 4 := by simpa using mulEq_19 1 (by linarith)
  have hτ : ∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show logFinrank_4 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, mulEq_19 _ (by rw [hHkEq]; nlinarith)⟩
    · show logFinrank_4 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact hfsImpl, idealMembershipAddBound⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := naturalInequalityAt_7 f ψ
      show logFinrank_4 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h1Impl : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, mulEq_19 _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have hNormFinrankEqHlocNoeth_2 : logNorm H.U ≤ varLocalHeight H.U := (hlocNoeth H.U H.U hU0Aux hU0Aux).2.1
  have hXMemBound : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ logNorm H.U ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (logNorm H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hValuePos_46), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [hJA, hHkEq]; nlinarith [mul_le_mul_of_nonneg_right hPowLeT_2 hValuePos_26]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ logNorm H.U / J := by
        rw [le_div_iff₀ hIdealEqBy, mul_assoc, htJ]; exact hNormFinrankEqSmall
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have hValueNonneg_63 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hM0Aux hUse_10) hFrame4) hU0Aux
  have hNormFinrankEqBy_2 : logNorm M' ≤ (k' : ℝ) * J := by
    rw [hM', (hlocNoeth _ _ (mul_ne_zero (mul_ne_zero hM0Aux hUse_10) hFrame4) hU0Aux).2.2.1,
      (hlocNoeth _ _ (mul_ne_zero hM0Aux hUse_10) hFrame4).2.2.1, (hlocNoeth _ _ hM0Aux hUse_10).2.2.1]
    have hMle := (hlocNoeth H.M H.M hUse_10 hUse_10).2.1
    rw [hJA, hHkEq]
    nlinarith [mul_le_mul_of_nonneg_right hPowLeT_2 hValuePos_26, mul_le_mul_of_nonneg_right hk2Aux hValuePos_26, mul_le_mul_of_nonneg_right hkkImpl hValuePos_26]
  have hcalc := placeCarrier_2 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J hMulLeJ hcKAux h1s h5 hLogEq_237
  obtain ⟨q, hq, real60, hq'⟩ := hcalc (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' hLogFinrankEq_6 hτ hXMemBound hValueNonneg_63 hNormFinrankEqBy_2
  have hlq := ArithFlatCond.logBound_222 k (B k') c.θ hk3 evalAeval_8 q hq.two_le real60
  have hLogEqLogPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hValuePos_26 hLogEqLogPos.le); rwa [le_div_iff₀ hLogEqLogPos] at this
  have hi2Aux : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ hLogEqLogPos] at this; exact this.le
  have hi0Aux : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ hLogEqLogPos, one_mul]; exact hlq.1)
  obtain ⟨Y, e, hUse_4, hPosEq_2, hYLeMax, hOneLeMul_6, hSubEqHydef, hSizeBoundEq, hcommAux_2⟩ :=
    sumElimAux_5 F ι κ Φ Ψ n k c H q i hk3 hHouseEq_2 hq.two_le hi1 hi2Aux hi0Aux
  have isCM4 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [hJA, hHkEq]; nlinarith
  have hsize : ∀ l, RedBaseCond n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧ (B k' : ℝ) * (varLocalHeight (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, hUse_6, hErrBd⟩ := hSizeBoundEq l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left hErrBd (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(hUse_4 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [hOneLeMul_6, htJ]; exact hi1
      · exact hUse_6.trans isCM4
    · exact hUse_6.trans isCM4
    · rw [(hSubEqHydef f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact hUse_6.trans isCM4
  have extAux_5 : ∀ j, ArithFlatCond.CoeffSubmodDepCond (mvPolyExt c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := ArithFlatCond.useCard k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have lKCond : ∀ j, (mvPolyExt c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 := ArithFlatCond.useLeAdd k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have hAddEqHk : k + 3 ≤ k' := by simp only [hk', arithmeticFlat_2]; nlinarith
  have hMulEq_113 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have toNatAux_17 : ∀ j, CharZeroH k' (B k') J (mvPolyExt c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(lKCond j).trans hAddEqHk, fun m => ?_⟩
    have hb : |(mvPolyExt c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (extAux_5 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have hlpAux := (ArithFlatCond.logBound_84 (Nat.succ_le_of_lt (by positivity)) hb).trans
      (ArithFlatCond.logLeMul_14 k hk3)
    have hLogEqLogNonneg_18 : 0 ≤ Arithmetic.intHt ((mvPolyExt c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold Arithmetic.intHt; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * Arithmetic.intHt ((mvPolyExt c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) := mul_le_mul hMulNeg hlpAux hLogEqLogNonneg_18 hValuePos_26
      _ ≤ J := by rw [hJA, hHkEq]; nlinarith [mul_le_mul_of_nonneg_left hMulEq_113 hValuePos_26]
  obtain ⟨p, hp, σ, hpq, hCardEq_15, hkp, hkill⟩ := hq' Y e (mvPolyExt c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨toNatAux_17 j, hcommAux_2 j⟩) (fun _ _ => hPosEq_2)
  obtain ⟨submodMatrix_20, hDegNeZero⟩ := (ArithFlatCond.isUnitWittVector_6 (K := ResGeo.PFC p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p := fun l => submodMatrix_20 ^ e l * σ (Y l)
  have hSubmodMatrixEq_3 : ∀ l, z' l = submodMatrix_20 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [hSubmodMatrixEq_3, ← mul_assoc, ← mul_pow, hDegNeZero, one_pow, one_mul]
  have hK := hkill z' hz'
  have hIsUnitEqSubmodMatrix : IsUnit submodMatrix_20 := ⟨⟨submodMatrix_20, q, by rw [mul_comm]; exact hDegNeZero, hDegNeZero⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using hCardEq_15
  have hIsUnitEq_26 : IsUnit (σ M0) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hIsUnitEq_28 : IsUnit (σ H.M) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hPowBound_104 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', arithmeticFlat_2]; nlinarith
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have hSubmodEqBy_11 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [hNormLeMul f]))
  have inrAux_39 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ ht0Aux
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (hNormLeMul f), Nat.cast_add]
    linarith
  have inrInl_55 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, submodMatrix_20 ^ i, hIsUnitEqSubmodMatrix.pow i, hIsUnitEq_26, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, hLamUse, hRelativeLogHeightEqExp⟩ := inverseAux_4 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    hAddEqHk ht0Aux (fun l => rfl) inrInl_55 inrAux_39 hP.1 hP.2
  have h0 := hK _ hLamUse
  set zzA : ι → WittVectorSubfieldCarrier p := fun l => (submodMatrix_20 ^ i) ^ c.w l * σ (c.z l) with hzzImpl
  have hInlEq_49 : (fun l => z' (.inl l)) = zzA := funext fun l => by
    show submodMatrix_20 ^ e (.inl l) * σ (Y (.inl l)) = (submodMatrix_20 ^ i) ^ c.w l * σ (c.z l)
    rw [(hUse_4 l).1, (hUse_4 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, coeffAux_53, realAux_35⟩ := useAux_3 p n k ι κ c.ρ zzA hn
  obtain ⟨hB1, -, -, -⟩ := useAux_3 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have fIdentity : ∀ R' : ExpSr p n ι, ev (ResGeo.PFC p) (fun _ => n) z' (castEqLast p n R') =
      ev (ResGeo.PFC p) (fun _ : ι => n) zzA R' := fun R' => by rw [realAux_35, hInlEq_49]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D → aeval zzA f = (submodMatrix_20 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [ArithFlatCond.mvP7]
    exact ArithFlatCond.aevalEq_280 c.w (submodMatrix_20 ^ i) (fun l => σ (c.z l)) f D hf
  have kAux : ∀ j, aeval zzA (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have hArithFunctionBound : ∀ f, ev (ResGeo.PFC p) (fun _ : ι => n) zzA (mvPolySubfield p n (c.Λ f)) =
      ((submodMatrix_20 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have hUseEq : ∀ f, ∀ ψ ∈ c.use f, ev (ResGeo.PFC p) (fun _ : ι => n) zzA (mvPolySubfield p n (c.μ f ψ)) =
      ((submodMatrix_20 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (ResGeo.PFC p) (fun _ : ι => n) zzA (mvPolySubfield p n (c.Λ f)) * ev (ResGeo.PFC p) (fun _ : ι => n) zzA P = ∑ ψ ∈ c.use f,
        ev (ResGeo.PFC p) (fun _ : ι => n) zzA (mvPolySubfield p n (c.μ f ψ)) * ev (ResGeo.PFC p) (fun _ : ι => n) zzA (R f ψ) := fun f => by
    have := coeffAux_53 kAux _ (hRelativeLogHeightEqExp f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, fIdentity] at h0
  have hIsUnitEqIsUnitIffNeZero : IsUnit (z' (.inr (.inl 1))) := by rw [hSubmodMatrixEq_3, hYLeMax]; exact (hIsUnitEqSubmodMatrix.pow _).mul hIsUnitEq_28
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) (fun _ : ι => n) zzA (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (Arithmetic.AllDegreesForm.FpDual.PrimeIsUnitCond_2.coeffNeZero hIsUnitEqIsUnitIffNeZero))
    · exact h
  have htermA : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (ResGeo.PFC p) (fun _ : ι => n) zzA (R f ψ) = (submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) (fun _ : ι => n) zzA P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (submodMatrix_20 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (ResGeo.PFC p) (fun _ : ι => n) zzA (mvPolySubfield p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [hUseEq f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, hSubmodMatrixEq_3, (hSubEqHydef f ψ).1, (hSubEqHydef f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) = submodMatrix_20 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (submodMatrix_20 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, hSubmodEqBy_11 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, hArithFunctionBound f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => htermA f, ← Finset.sum_mul] at hsum
  have isIntegralAux_184 : ∑ f, (submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (submodMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) _ _]
    rw [sum_pow_char_pow]
  rw [isIntegralAux_184] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (Arithmetic.AllDegreesForm.FpDual.PrimeIsUnitCond_2.coeffNeZero ((hIsUnitEqSubmodMatrix.pow _).mul hPowBound_104)))
  · exact h
end Arithmetic.Flat
end
end

section -- P.M40474
noncomputable section
namespace Arithmetic.Flat.ArithFlatCond_5
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
/-- 构造满足重数条件的 L。 -/ theorem idealEqAsIdeal_2 (v : HeightOneSpectrum (𝓞 F)) {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ L : Ideal (𝓞 F), Ideal.span {a} = v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * L ∧ ¬ L ≤ v.asIdeal := by
  obtain ⟨L, hL⟩ := pow_multiplicity_dvd v.asIdeal (Ideal.span {a})
  refine ⟨L, hL, fun hle => ?_⟩
  have hb : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) := by
    intro h
    exact ha (Ideal.span_singleton_eq_bot.1 h)
  have hfin : FiniteMultiplicity v.asIdeal (Ideal.span {a}) := FiniteMultiplicity.of_prime_left (α := Ideal (𝓞 F)) v.prime hb
  have hle' : Ideal.span {a} ≤ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + 1) := by
    calc Ideal.span {a} = v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * L := hL
      _ ≤ v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * v.asIdeal := Ideal.mul_mono_right hle
      _ = v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + 1) := (pow_succ _ _).symm
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 hle')
/-- 用反证法证明 L (v.asIdeal ^ n) 的互素性。 -/ theorem isCoprimeAsIdeal_2 (v : HeightOneSpectrum (𝓞 F)) {L : Ideal (𝓞 F)} (hL : ¬ L ≤ v.asIdeal) (n : ℕ) :
    IsCoprime L (v.asIdeal ^ n) := by
  refine IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  by_contra h
  exact hL ((v.isMaximal.eq_of_le h le_sup_right).symm ▸ le_sup_left)
/-- 选取 ε 使 1 - ε ∈ v.asIdeal ^ e v。 -/ theorem asIdealMembership_6 (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    {v : HeightOneSpectrum (𝓞 F)} (hvAux : v ∈ S) {a : 𝓞 F} (ha : a ≠ 0) : ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S, w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v), ε * y ∈ Ideal.span {a} * ∏ w ∈ S, w.asIdeal ^ e w := by
  classical
  obtain ⟨L, hL, basisAux_18⟩ := idealEqAsIdeal_2 v ha
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (𝓞 F), Q = ∏ w ∈ S.erase v, w.asIdeal ^ e w := ⟨_, rfl⟩
  have hcop : IsCoprime (L * Q) (v.asIdeal ^ e v) := by
    refine IsCoprime.mul_left (isCoprimeAsIdeal_2 v basisAux_18 _) ?_
    rw [hQ]
    refine IsCoprime.prod_left fun w hw => ?_
    exact HeightOneSpectrum.isCoprime_pow_of_ne w v (Finset.ne_of_mem_erase hw) _ _
  have h1 : (1 : 𝓞 F) ∈ L * Q ⊔ v.asIdeal ^ e v := by
    rw [hcop.sup_eq]; exact Submodule.mem_top
  obtain ⟨ε, hε, b, hb, hExpEqBy_3⟩ := Submodule.mem_sup.1 h1
  refine ⟨ε, ?_, ?_, ?_⟩
  · have : 1 - ε = b := by rw [← hExpEqBy_3]; ring
    rw [this]; exact hb
  · intro w hw hwv
    have hAevalEqZero_2 : Q ≤ w.asIdeal ^ e w := by
      rw [hQ]
      exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ e w) (Finset.mem_erase.2 ⟨hwv, hw⟩))
    exact hAevalEqZero_2 ((show L * Q ≤ Q from Ideal.mul_le_right) hε)
  · intro y hy
    have hmem : ε * y ∈ (L * Q) * v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v) := Ideal.mul_mem_mul hε hy
    have heq : (L * Q) * v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v) = Ideal.span {a} * ∏ w ∈ S, w.asIdeal ^ e w := by
      rw [← Finset.mul_prod_erase S (fun w => w.asIdeal ^ e w) hvAux, pow_add, ← hQ]
      conv_rhs => rw [hL]
      ring
    rw [← heq]; exact hmem
/-- 改写后证明左端元素属于 ∏ w ∈ S, w.asIdeal ^ e w。 -/ theorem sumMemAsIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (ε : HeightOneSpectrum (𝓞 F) → 𝓞 F) (h1 : ∀ v ∈ S, 1 - ε v ∈ v.asIdeal ^ e v)
    (h2 : ∀ v ∈ S, ∀ w ∈ S, w ≠ v → ε v ∈ w.asIdeal ^ e w) : 1 - ∑ v ∈ S, ε v ∈ ∏ w ∈ S, w.asIdeal ^ e w := by
  classical
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · refine Submodule.mem_iInf _ |>.2 fun w => Submodule.mem_iInf _ |>.2 fun hw => ?_
    rw [← Finset.add_sum_erase S ε hw]
    have : 1 - (ε w + ∑ v ∈ S.erase w, ε v) = (1 - ε w) - ∑ v ∈ S.erase w, ε v := by ring
    rw [this]
    refine Ideal.sub_mem _ (h1 w hw) (Ideal.sum_mem _ fun v hvAux => ?_)
    exact h2 v (Finset.mem_of_mem_erase hvAux) w hw (Finset.ne_of_mem_erase hvAux).symm
  · intro v _ w _ hvw
    exact HeightOneSpectrum.isCoprime_pow_of_ne v w hvw _ _
end Arithmetic.Flat.ArithFlatCond_5
end
end

section -- P.M56634
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF NumberField modularCard Arithmetic.AllDegreesForm Module
open Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond.IdealBirationalCond (houseLeB logBound_21)
/-- 清除分母后证明条件 ArithFlatCond_8。 -/ theorem hcomapEqArith : ArithFlatCond_8 := by
  intro hcomapEq hBEImpl F _ _ n hn
  obtain ⟨hL, coeffFinsupp_4, hLogEq_5, -, -⟩ := Arithmetic.AllDegreesForm.FpDual.Data.finrankBoundValueNonneg F
  unfold Arithmetic.AllDegreesForm.FpDual.Data.logAux_25 Arithmetic.AllDegreesForm.FpDual.Data.logFinrank_3 at hLogEq_5
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have algebraMapAux_150 : (finrank ℚ F : ℝ) * logRootDiscr F = Real.log |(discr F : ℝ)| := by
    unfold logRootDiscr; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (logRootDiscr F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, algebraMapAux_150, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨derivationMvPoly_14, hIsIntegralEqBy_10, hInlEq_4⟩ := hBEImpl F I (fun _ => Real.exp (logRootDiscr F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hNormLeD, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hIsIntegralEqBy_10
  have hμ : 0 < finrankExp F := by linarith
  have hValueNonneg : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (hInlEq_4 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < finrankExp F * Real.exp (logRootDiscr F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * finrankExp F * Real.exp (logRootDiscr F) with hBdefA
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hL
    rw [hBdefA]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : varLocalHeight (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * finrankExp F) + logRootDiscr F) := by
    have h := logBound_21 (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (houseLeB (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, hBdefA, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hInlEq_4 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ hValueNonneg, fun x => hcomapEq F n δ x hNormLeD, ?_, ?_⟩
  · unfold logFinrank_4
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * finrankExp F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + logRootDiscr F)) := mul_le_mul_of_nonneg_left hLogEq_5 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + logRootDiscr F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + logRootDiscr F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * logRootDiscr F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold logFinrank_4
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith
end Arithmetic.Flat
end
end
